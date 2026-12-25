module
public import Std
@[expose] public section
namespace Circle
abbrev Profile (n : Nat) := Fin n → Int
def hit {n : Nat} (x y : Fin n) : Int := if x = y then 1 else 0
def arc {n : Nat} [NeZero n] (s : Fin n) : Nat → Profile n
  | 0 => fun _ => 0
  | k+1 => fun y => arc s k y + hit (s + Fin.ofNat n k) y
variable {n : Nat} [NeZero n]
def inv (x : Fin n) := Fin.ofNat n (n - x.val)
def tot {α : Type} (xs : List α) (f : α → Int) := (xs.map f).sum
def S (f : Fin n → Int) := tot (List.finRange n) f
def D (f : Profile n) (x : Fin n) := f x - f (x + inv 1)
abbrev Tile := Option Nat
def tile (s : Fin n) : Tile → Profile n
  | some k => arc s k
  | none => fun x => -hit s x
def len : Tile → Nat
  | some k => k
  | none => 1
def sign : Tile → Int
  | some _ => 1
  | none => -1
def put (f : Profile n) (a : Tile) (s : Fin n) : Profile n :=
  fun x => f x + tile s a x
def rot (t : Fin n) (f : Profile n) : Profile n := fun x => f (x+t)
def exactTwo (f : Profile n) : Int :=
  if (List.finRange n).all (fun x => f x == 2) then 1 else 0
def C : List Tile → Profile n → Int
  | [], f => exactTwo f
  | a::as, f => S (fun s => C as (put f a s))
def omitSum : List Tile → (Tile → List Tile → Int) → Int
  | [], _ => 0
  | a::as, F => F a as + omitSum as (fun b bs => F b (a::bs))
abbrev Counter (n : Nat) := List Tile → Profile n → Int
def term (K : Counter n) (v : Fin n) (f : Profile n) (a : Tile) (bs : List Tile) :=
  sign a * (K bs (put f a (v + inv (Fin.ofNat n (len a)))) - K bs (put f a v))
def pivot (f : Profile n) : Option (Fin n) :=
  (List.finRange n).find? (fun v => D f v != 0)
def solve : Nat → Counter n
  | 0, _, f => exactTwo f
  | _+1, [], f => exactTwo f
  | k+1, a::as, f =>
    match pivot f with
    | none => (n : Int) * solve k as (put f a 0)
    | some v => omitSum (a::as) (term (solve k) v f) / D f v
def covered (f : Profile n) : Int :=
  if (List.finRange n).all (fun x => 2 ≤ f x) then 1 else 0
def placements : List Nat → Profile n → Int
  | [], f => covered f
  | a::as, f => S (fun s => placements as (fun x => f x + arc s a x))
def augment (ls : List Nat) := ls.map some ++ [none]
def count (n : Nat) [NeZero n] (a : Nat) (ls : List Nat) : Int :=
  solve (ls.length+1) (augment ls) (arc (0 : Fin n) a)
end Circle
namespace Circle
variable {n : Nat} [NeZero n]
structure Jumps (n : Nat) where
  sites : List (Fin n)
  value : Profile n
def Jumps.valid (j : Jumps n) (f : Profile n) : Prop :=
  (∀ x, j.value x = D f x) ∧ ∀ x, x ∉ j.sites → j.value x = 0
def Jumps.add (j : Jumps n) (a : Tile) (s : Fin n) : Jumps n :=
  let t := s + Fin.ofNat n (len a)
  ⟨s::t::j.sites, fun x => j.value x + sign a * (hit s x - hit t x)⟩
def Jumps.find (j : Jumps n) :=
  j.sites.find? (fun v => j.value v != 0)
def remaining (ls : List Tile) :=
  tot ls (fun a => sign a * (len a : Int))
structure Stats where
  answer : Int
  leaves : Nat
  nodes : Nat
  deriving Repr
def collect : List Tile → (Tile → List Tile → Stats) → Stats
  | [], _ => ⟨0,0,0⟩
  | a::as, F =>
    let x := F a as
    let y := collect as (fun b bs => F b (a::bs))
    ⟨x.answer+y.answer, x.leaves+y.leaves, x.nodes+y.nodes⟩
abbrev Runner (n : Nat) := List Tile → Jumps n → Stats
def children (K : Runner n) (v : Fin n) (j : Jumps n) (a : Tile) (bs : List Tile) : Stats :=
  let p := K bs (j.add a (v + inv (Fin.ofNat n (len a))))
  let q := K bs (j.add a v)
  ⟨sign a * (p.answer-q.answer), p.leaves+q.leaves, p.nodes+q.nodes⟩
def leaf (j : Jumps n) : Stats := ⟨if j.find.isNone then 1 else 0,1,1⟩
def run : Nat → Runner n
  | 0, _, j => leaf j
  | _+1, [], j => leaf j
  | k+1, a::as, j =>
    match j.find with
    | none =>
      let x := run k as (j.add a 0)
      ⟨(n : Int) * x.answer, x.leaves, 1+x.nodes⟩
    | some v =>
      let x := collect (a::as) (children (run k) v j)
      ⟨x.answer / j.value v, x.leaves, 1+x.nodes⟩
def fast (n : Nat) [NeZero n] (a : Nat) (ls : List Nat) :=
  let j : Jumps n := ⟨[],fun _ => 0⟩
  run (ls.length+1) (augment ls) (j.add (some a) 0)
def leavesMax : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*(leavesMax k+leavesMax k)
def nodesMax : Nat → Nat
  | 0 => 1
  | k+1 => 1+(k+1)*(nodesMax k+nodesMax k)
def factorial : Nat → Nat
  | 0 => 1
  | k+1 => (k+1) * factorial k
def pairs (n a b c d : Nat) :=
  (if a+b=n then 1 else 0)+(if a+c=n then 1 else 0)+
  (if a+d=n then 1 else 0)+(if b+c=n then 1 else 0)+
  (if b+d=n then 1 else 0)+(if c+d=n then 1 else 0)+
  (if a=1 then 1 else 0)+(if b=1 then 1 else 0)+
  (if c=1 then 1 else 0)+(if d=1 then 1 else 0)
def score (n p : Nat) : Int := 24 + (2*(n:Int)-12)*p + (p:Int)*(p-1 : Int)
end Circle
namespace Circle
variable {n : Nat} [NeZero n]
abbrev Walks (n : Nat) := List (Fin n × Nat)
def visits : Walks n → Profile n
  | [] => fun _ => 0
  | (x,k)::w => fun y => arc x k y + visits w y
def ends (w : Walks n) := w.map fun p => p.1 + Fin.ofNat n p.2
def span (w : Walks n) := (w.map Prod.snd).sum
def ticks (a : List (Fin n)) (v : Fin n) := tot a (fun x => hit x v)
def multiplicity (xs : List Nat) := (xs.map Nat.succ).prod
def smallResidue (n s w : Nat) :=
  w ≤ s ∨ (n ≤ w ∧ w ≤ n+s) ∨ (2*n ≤ w ∧ w ≤ 2*n+s)
end Circle
namespace Circle
abbrev Block := List Nat
abbrev Blocks := List Block
def cuts : Block → List (Block × Block)
  | [] => [([],[])]
  | x::xs => (cuts xs).map (fun p => (x::p.1,p.2)) ++
              (cuts xs).map (fun p => (p.1,x::p.2))
def sigma {α : Type} (l : List α) (g : α → Nat) := (l.map g).sum
def partitions : Nat → Block → List Blocks
  | _, [] => [[]]
  | 0, _::_ => []
  | k+1, x::xs =>
    (cuts xs).flatMap fun p => (partitions k p.2).map ((x::p.1) :: ·)
def res (n : Nat) (a : Block) := a.sum % n
def interaction (n : Nat) (a b : Block) : Nat :=
  (a.length+res n a)*b.length+a.length*res n b
def pairSum (n : Nat) : Blocks → Nat
  | [] => 0
  | a::bs => sigma bs (interaction n a) + pairSum n bs
def crossWeight (n : Nat) (a v : Block) : Nat :=
  (a.length+res n a)*v.length+a.length*res n v
def blockMass (n : Nat) (w : Block → Nat) (bs : Blocks) : Nat :=
  n^bs.length * (bs.map w).prod
def directPair (n : Nat) (w : Block → Nat) (s : Nat) (bs : Blocks) : Nat × Nat :=
  if sigma bs (res n) = s then
    (blockMass n w bs, blockMass n w bs * pairSum n bs)
  else (0,0)
def bump (k c : Nat) (p : Nat × Nat) := (k*p.1, k*(p.2+c*p.1))
def liftBlock (n : Nat) (w : Block → Nat) (s : Nat) (a v : Block) (p : Nat × Nat) :=
  if res n a + res n v = s then bump (n*w a) (crossWeight n a v) p else (0,0)
def plusPair (x y : Nat × Nat) := (x.1+y.1,x.2+y.2)
def sumPairs {α : Type} (l : List α) (f : α → Nat × Nat) :=
  (sigma l fun x => (f x).1, sigma l fun x => (f x).2)
def partDP (n : Nat) (w : Block → Nat) : Nat → Block → Nat × Nat
  | _, [] => (1,0)
  | 0, _::_ => (0,0)
  | k+1, x::xs => sumPairs (cuts xs) (fun p =>
      liftBlock n w (res n (x::xs)) (x::p.1) p.2 (partDP n w k p.2))
def unscaled (n : Nat) (w : Block → Nat) (s : Nat) (bs : Blocks) : Nat × Nat :=
  if sigma bs (res n) = s then
    (n^(bs.length-1)*(bs.map w).prod,
     n^(bs.length-2)*(bs.map w).prod * pairSum n bs)
  else (0,0)
def firstChoices : Block → Nat
  | [] => 0
  | _::xs => (cuts xs).length
def splitMask : Block → List Bool → Block × Block
  | [], _ => ([],[])
  | _::_, [] => ([],[])
  | x::xs, b::bs =>
    let t := splitMask xs bs
    if b then (x::t.1,t.2) else (t.1,x::t.2)
def allMasks : Nat → List (List Bool)
  | 0 => [[]]
  | k+1 => (allMasks k).map (true::·) ++ (allMasks k).map (false::·)
end Circle
namespace Circle
variable {n : Nat} [NeZero n]
def dif (x y : Fin n) : Profile n := fun v => hit x v - hit y v
def stepD (f : Profile n) (a x : Fin n) : Profile n :=
  fun v => f v + (hit x v - hit (x+a) v)
def Bal : List (Fin n) → Profile n → Int
  | [], f => if (List.finRange n).all (fun v => f v == 0) then 1 else 0
  | a::as, f => S (fun x => Bal as (stepD f a x))
def diffB (as : List (Fin n)) (f : Profile n) (a : Fin n) :=
  Bal as (stepD f a (inv a)) - Bal as (stepD f a 0)
def squareD (a b c d : Fin n) : Profile n :=
  fun v => (hit (inv c) v + hit (inv d) v) - (hit a v + hit b v)
def meetsD (a b c d : Fin n) : Int :=
  if a+c=0 ∨ a+d=0 ∨ b+c=0 ∨ b+d=0 then 1 else 0
def opp (x y : Fin n) : Int := if x+y=0 then 1 else 0
def Q4 (n : Nat) (x y z : Int) := 6 + ((n:Int)-4)*(x+y+z) + x*y + x*z + y*z
def Qcross (x y z w : Int) := x+y+z+w - x*y - x*z - y*w - z*w
def Qbranch (n : Nat) (ab cd ce de ac ad ae bc bd be : Int) :=
  (2*(n:Int)-6)*ab + Q4 n cd ce de -
    (Qcross ac ad bc bd + Qcross ac ae bc be + Qcross ad ae bd be)
def scoreD (n : Nat) (p : Int) : Int := 24 + (2*(n:Int)-12)*p + p*(p-1)
def P5 (a b c d e : Fin n) :=
  opp a b+opp a c+opp a d+opp a e+opp b c+opp b d+opp b e+opp c d+opp c e+opp d e
end Circle
namespace Circle
abbrev Times := Nat → Nat
def readyD (a : Times) (xs : List Nat) (t : Nat) :=
  xs.filter (fun x => decide (a x ≤ t))
def rooms (a : Times) (xs : List Nat) (i : Nat) : List Nat → List Nat
  | [] => []
  | t::ts => ((readyD a xs t).length-(i+1)) :: rooms a xs (i+1) ts
def schedules (a : Times) (xs : List Nat) : List Nat → List (List Nat)
  | [] => [[]]
  | t::ts => (readyD a xs t).flatMap (fun x => (schedules a (xs.erase x) ts).map (fun l => x::l))
def allowedD (a : Times) : List Nat → List Nat → Prop
  | [], [] => True
  | x::xs, t::ts => a x ≤ t ∧ allowedD a xs ts
  | _, _ => False
def orderedD (ts : List Nat) := ts.Pairwise (· ≤ ·)
def prefixOK (a : Times) (xs : List Nat) (i : Nat) : List Nat → Prop
  | [] => True
  | t::ts => i < (readyD a xs t).length ∧ prefixOK a xs (i+1) ts
def contactsD (a : Times) : List Nat → List Nat → Nat
  | _::ys, t::ts => (readyD a ys t).length + contactsD a ys ts
  | _, _ => 0
variable {n : Nat} [NeZero n]
def clk (r x : Fin n) := (x+inv r).val
def orderedWalk (a : Times) : List Nat → List Nat → List Nat → Prop
  | [], [], [] => True
  | y::ys, t::ts, g::gs => a y+g=t ∧ orderedWalk a ys ts gs
  | _, _, _ => False
def recordD (xs : List Nat) (A : Nat → Fin n) (B : List (Fin n)) (s : Nat) (ys : List Nat)
    (w : Walks n) := ys.Perm xs ∧ w.map Prod.fst=ys.map A ∧ ends w=B ∧ span w=s
def meetsPool (p q : Fin n × Nat) :=
  ∃ i j : Nat, i≤p.2 ∧ j≤q.2 ∧ p.1+Fin.ofNat n i=q.1+Fin.ofNat n j
def choosesFirst (a : Times) : List Nat → List Nat → Prop
  | [], [] => True
  | x::xs, t::ts => a x ≤ t ∧ (∀ y∈xs, a y≤t → x≤y) ∧ choosesFirst a xs ts
  | _, _ => False
def offsetYes (x y : Fin n) (a b : Nat) : Int :=
  if clk x (y+Fin.ofNat n b) ≤ a+b then 1 else 0
def flipD (x y : Fin n) (a b u v : Nat) :=
  a+b=u+v ∧ x+Fin.ofNat n u=y+Fin.ofNat n b ∧
    y+Fin.ofNat n v=x+Fin.ofNat n a ∧ meetsPool (x,u) (y,v)
def meetList (p : Fin n × Nat) (w : Walks n) :=
  w.filter (fun q => offsetYes p.1 q.1 p.2 q.2 == 1)
def totalMeet : Walks n → Nat
  | [] => 0
  | p::w => (meetList p w).length + totalMeet w
end Circle
namespace Circle
def chooseSpc : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => chooseSpc n k + chooseSpc n (k+1)
def fallSpc (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (n-k) * fallSpc n k
def addSpc : Nat → Nat → Block → Block
  | _, _, [] => []
  | 0, b, x::xs => (x+b)::xs
  | k+1, b, x::xs => x :: addSpc k b xs
def posSpc (xs : Block) := ∀ a ∈ xs, 0 < a
def compsSpc : Nat → Nat → List Block
  | 0, 0 => [[]]
  | 0, _+1 => []
  | _+1, 0 => []
  | r+1, t+1 => (compsSpc r t).map (1 :: ·) ++
      (compsSpc (r+1) t).map (addSpc 0 1)
def weakSpc (r t : Nat) := (compsSpc r (t+r)).map (List.map Nat.pred)
def capSpc (n : Nat) : Nat → Block → Bool
  | 0, _ => true
  | _+1, [] => true
  | k+1, x::xs => decide (x < n) && capSpc n k xs
def boundedSpc (n k r t : Nat) := (compsSpc r t).filter (capSpc n k)
def admSpc (n r s : Nat) := boundedSpc n r r (2*n+s)
def masksSpc := allMasks
def weaveSpc : List Bool → Block → Block → Block
  | true::l, x::xs, ys => x::weaveSpc l xs ys
  | false::l, xs, y::ys => y::weaveSpc l xs ys
  | _, _, _ => []
def wordsSpc (n : Nat) : Nat → List Block
  | 0 => [[]]
  | k+1 => (List.range n).flatMap fun x => (wordsSpc n k).map (x :: ·)
def sumsSpc (n s : Nat) : Block :=
  (List.range 3).flatMap fun j => (List.range (s+1)).map (fun b => j*n+b)
def decodeSpc (n s : Nat) (m : List Bool) (t : Nat) (w : Block) : Block :=
  let u := w.take (m.count true - 1)
  let v := w.drop (m.count true - 1)
  weaveSpc m ((t-u.sum)::u) ((2*n+s-t-v.sum)::v)
def overSpc (n r s : Nat) :=
  (masksSpc r).flatMap fun m =>
    (sumsSpc n s).flatMap fun t => (wordsSpc n (r-2)).map (decodeSpc n s m t)
def splitSpc (n s : Nat) (a : Block) : Bool :=
  (cuts a).any fun p => !p.1.isEmpty && !p.2.isEmpty && decide (res n p.1 ≤ s)
def legsSpc (n s : Nat) : Nat → Block → Prop
  | x, [] => x+s<n
  | x, y::ys => x+s<y ∧ legsSpc n s y ys
def distSpc (n s : Nat) : Nat → Block → Block
  | x, [] => [n-x-s]
  | x, y::ys => (y-x-s)::distSpc n s y ys
def sitesSpc (s : Nat) : Nat → Block → Block
  | _, [] => []
  | _, [_] => []
  | x, a::b::l => (x+s+a)::sitesSpc s (x+s+a) (b::l)
def rowsSpc (n r s : Nat) := (compsSpc r (n-r*s)).map (sitesSpc s 0)
def anchorSpc (n r : Nat) := (wordsSpc n (r-1)).map (0 :: ·)
def shuffleSpc (ys : Block) :=
  (schedules (fun _ => 0) ys (List.replicate ys.length 0)).map (0 :: ·)
def startsSpc (n r s : Nat) := (rowsSpc n r s).flatMap shuffleSpc
end Circle
namespace Circle
def permDrp (n : Nat) (p : Times) : Prop :=
  (∀ i, n ≤ i → p i = i) ∧ (∀ i j, p i = p j → i = j) ∧ (∀ j, ∃ i, p i = j)
def swapDrp (n i j : Nat) := if j = n then i else if j = i then n else j
def insDrp (n : Nat) (p : Times) (i : Nat) : Times := fun j => p (swapDrp n i j)
def permsDrp : Nat → List Times
  | 0 => [id]
  | n+1 => (permsDrp n).flatMap fun p => (List.range (n+1)).map (insDrp n p)
def dropsDrp (n : Nat) (p : Times) := sigma (List.range n) (fun i => if p i < i then 1 else 0)
def fixDrp (n : Nat) (p : Times) := sigma (List.range n) (fun i => if p i = i then 1 else 0)
def sumDrp (C : Nat → Nat → Nat) (r s : Nat) := sigma (permsDrp r) (fun p =>
  if dropsDrp r p = 2 ∧ fixDrp r p ≤ s then C (s-fixDrp r p+r-1) (r-1) else 0)
def skipDrp (a j : Nat) := if j<a then j else j+1
def backDrp (a j : Nat) := if j<a then j else j-1
def liftDrp (a : Nat) (p : Times) : Times := fun j =>
  if j = a then a else skipDrp a (p (backDrp a j))
def eraseDrp (a : Nat) (p : Times) : Times := fun j => backDrp a (p (skipDrp a j))
def hitsDrp (n d f : Nat) (p : Times) :=
  if dropsDrp n p = d ∧ fixDrp n p = f then 1 else 0
def numDrp (n d f : Nat) := sigma (permsDrp n) (hitsDrp n d f)
def derDrp (n d : Nat) := numDrp n d 0
def HDrp (n : Nat) := 2^(n-1) - n
def stableDrp (n : Nat) (p c : Times) := ∀ i, i < n → c (p i) = c i
def sameDrp (n : Nat) (p : Times) (i j : Nat) := ∀ c, stableDrp n p c → c i = c j
def singleDrp (n : Nat) (p : Times) := ∀ i, i < n → ∀ j, j < n → sameDrp n p i j
noncomputable def markDrp (n : Nat) (p : Times) : Nat :=
  @ite Nat (singleDrp n p) (Classical.propDecidable _) 1 0
noncomputable def cycDrp (n d : Nat) :=
  sigma (permsDrp n) (fun p => markDrp n p * hitsDrp n d 0 p)
def sourcesDrp (n : Nat) (p : Times) := (List.range n).filter (fun i => decide (p i < i))
def pairDrp (n : Nat) (p : Times) := ∃ a b,
  sourcesDrp n p = [a,b] ∧ ¬sameDrp n p a b ∧
  ∀ i, i<n → sameDrp n p i a ∨ sameDrp n p i b
noncomputable def doubleMarkDrp (n : Nat) (p : Times) : Nat :=
  @ite Nat (pairDrp n p) (Classical.propDecidable _) 1 0
noncomputable def twinsDrp (n : Nat) :=
  sigma (permsDrp n) (fun p => doubleMarkDrp n p * hitsDrp n 2 0 p)
def iterateDrp (p : Times) (i : Nat) : Nat → Nat
  | 0 => i
  | k+1 => p (iterateDrp p i k)
def exampleDrp (r : Nat) : Times := fun i =>
  if r ≤ i then i else if i = 0 then 2 else if i = 1 then 0 else if i+1 = r then 1 else i+1
end Circle
namespace Circle
def readSep (a : Block) (i : Nat) := a[i]?.getD 0
theorem read_mapSep {r i : Nat} (f : Times) (h : i < r) :
    readSep ((List.range r).map f) i = f i := by sorry
theorem rebuildSep {r : Nat} {a : Block} (ha : a.length = r) :
    (List.range r).map (readSep a) = a := by sorry
theorem read_sumSep {r : Nat} {a : Block} (ha : a.length = r) :
    sigma (List.range r) (readSep a) = a.sum := by sorry
theorem eq_readSep {r : Nat} {a b : Block} (ha : a.length = r) (hb : b.length = r)
    (e : ∀ i, i < r → readSep a i = readSep b i) : a=b := by sorry
theorem perm_readSep {r : Nat} {a : Block} (ha : a.Perm (List.range r)) :
    ∃ p, permDrp r p ∧ (List.range r).map p = a := by sorry
variable {n r s : Nat} [NeZero n]
def startsSep (n : Nat) [NeZero n] (a : Block) (i : Nat) := Fin.ofNat n (readSep a i)
def walksSep (r : Nat) (x : Nat → Fin n) (a : Times) : Walks n :=
  (List.range r).map fun i => (x i,a i)
def endSep (x : Nat → Fin n) (a : Times) (i : Nat) := x i + Fin.ofNat n (a i)
omit [NeZero n] in
theorem spanSep (x : Nat → Fin n) (a : Times) : span (walksSep r x a) = sigma (List.range r) a := by sorry
omit [NeZero n] in
theorem initSep (x : Nat → Fin n) (a : Times) :
    (walksSep r x a).map Prod.fst = (List.range r).map x := by sorry
theorem endsSep (x : Nat → Fin n) (a : Times) :
    ends (walksSep r x a) = (List.range r).map (endSep x a) := by sorry
omit [NeZero n] in
theorem rebuild_walksSep (x : Nat → Fin n) (w : Walks n)
    (h : (List.range r).map x = w.map Prod.fst) :
    walksSep r x (readSep (w.map Prod.snd)) = w := by sorry
theorem matchingSep (x : Nat → Fin n) (a : Times)
    (massEq : sigma (List.range r) a = 2*n+s) (hs : s<n) :
    (∀ v, 2 ≤ visits (walksSep r x a) v) ↔
      ∃ p g : Times, permDrp r p ∧ sigma (List.range r) g = s ∧
        ∀ i, i < r → endSep x a i = endSep (x ∘ p) g i := by sorry
def winsSep (r s : Nat) (x : Nat → Fin n) :=
  (weakSpc r (2*n+s)).filter fun a =>
    (a.all fun t => decide (0<t ∧ t<n)) &&
    (List.finRange n).all fun v => decide (2 ≤ visits (walksSep r x (readSep a)) v)
theorem win_iffSep (x : Nat → Fin n) (a : Block) :
    a ∈ winsSep r s x ↔ a.length = r ∧ a.sum = 2*n+s ∧
      (∀ i, i<r → 0 < readSep a i ∧ readSep a i < n) ∧
      (∀ v, 2 ≤ visits (walksSep r x (readSep a)) v) := by sorry
theorem win_ndSep (r s : Nat) (x : Nat → Fin n) : (winsSep r s x).Nodup := by sorry
def recoverSep (r : Nat) (x : Nat → Fin n) (p g : Times) :=
  (List.range r).map fun i => (endSep (x ∘ p) g i + inv (x i)).val
theorem recover_eqSep (x : Nat → Fin n) (p a g : Times)
    (b : ∀ i, i<r → a i<n)
    (e : ∀ i, i<r → endSep x a i = endSep (x ∘ p) g i) :
    (List.range r).map a = recoverSep r x p g := by sorry
theorem general_upperSep (x : Nat → Fin n) (hr : 0<r) (hs : s<n) :
    (winsSep r s x).length ≤ factorial r * chooseSpc (s+r-1) (r-1) := by sorry
def sortedSep (r s : Nat) (x : Nat → Fin n) :=
  (∀ i, i<r → (x i).val + s < n) ∧
  (∀ i j, i<j → j<r → (x i).val + s < (x j).val)
theorem bounded_gapSep {g : Times} (e : sigma (List.range r) g = s) {i : Nat} (hi : i<r) :
    g i ≤ s := by sorry
theorem end_valSep (x : Nat → Fin n) (p g : Times) (h : sortedSep r s x)
    (hp : permDrp r p) (eg : sigma (List.range r) g = s) (i : Nat) (hi : i<r) :
    (endSep (x ∘ p) g i).val = (x (p i)).val + g i := by sorry
theorem recover_endSep (x : Nat → Fin n) (p g : Times) (i : Nat) (hi : i < r) :
    endSep x (readSep (recoverSep r x p g)) i = endSep (x ∘ p) g i := by sorry
theorem recover_partSep (x : Nat → Fin n) (p g : Times) (h : sortedSep r s x)
    (hp : permDrp r p) (eg : sigma (List.range r) g = s) (i : Nat) (hi : i<r) :
    let a := readSep (recoverSep r x p g) i
    a < n ∧ a + (x i).val = (x (p i)).val + g i + n*(if p i < i then 1 else 0) ∧
    (0<a ↔ (if p i = i then 1 else 0) ≤ g i) := by sorry
theorem sigma_addSep (l : Block) (a b : Times) :
    sigma l (fun i => a i + b i) = sigma l a + sigma l b := by sorry
theorem recover_sumSep (x : Nat → Fin n) (p g : Times) (h : sortedSep r s x)
    (hp : permDrp r p) (eg : sigma (List.range r) g = s) :
    (recoverSep r x p g).sum = n*dropsDrp r p+s := by sorry
theorem recover_winSep (x : Nat → Fin n) (p g : Times) (h : sortedSep r s x)
    (hp : permDrp r p) (eg : sigma (List.range r) g = s) (hs : s<n) :
    recoverSep r x p g ∈ winsSep r s x ↔
      dropsDrp r p = 2 ∧ ∀ i, i<r → (if p i = i then 1 else 0) ≤ g i := by sorry
theorem recover_injSep (x : Nat → Fin n) (h : sortedSep r s x)
    {p q g t : Times} (hp : permDrp r p) (hq : permDrp r q)
    (eg : sigma (List.range r) g = s) (et : sigma (List.range r) t = s)
    (e : recoverSep r x p g = recoverSep r x q t) :
    p = q ∧ ∀ i, i<r → g i = t i := by sorry
def addFixSep (p : Times) (a : Block) (i : Nat) :=
  readSep a i + (if p i = i then 1 else 0)
theorem addFix_sumSep (p : Times) {a : Block} (m : a ∈ weakSpc r (s-fixDrp r p))
    (b : fixDrp r p ≤ s) : sigma (List.range r) (addFixSep p a) = s := by sorry
theorem subFixSep (p g : Times) (e : sigma (List.range r) g = s)
    (b : ∀ i, i<r → (if p i = i then 1 else 0) ≤ g i) :
    fixDrp r p ≤ s ∧ ∃ a ∈ weakSpc r (s-fixDrp r p), ∀ i, i<r → addFixSep p a i = g i := by sorry
def fiberSep (r s : Nat) (x : Nat → Fin n) (p : Times) : List Block :=
  if dropsDrp r p = 2 ∧ fixDrp r p ≤ s then
    (weakSpc r (s-fixDrp r p)).map (fun a => recoverSep r x p (addFixSep p a))
  else []
theorem mem_fiberSep (x : Nat → Fin n) (p : Times) (a : Block) :
    a ∈ fiberSep r s x p ↔
      (dropsDrp r p = 2 ∧ fixDrp r p ≤ s) ∧
      ∃ b ∈ weakSpc r (s-fixDrp r p), recoverSep r x p (addFixSep p b) = a := by sorry
theorem fibers_winSep (x : Nat → Fin n) (h : sortedSep r s x) (hs : s<n) (a : Block) :
    a ∈ (permsDrp r).flatMap (fiberSep r s x) ↔ a ∈ winsSep r s x := by sorry
theorem fibers_ndSep (x : Nat → Fin n) (h : sortedSep r s x) :
    ((permsDrp r).flatMap (fiberSep r s x)).Nodup := by sorry
theorem sorted_countSep (x : Nat → Fin n) (hr : 0<r) (hs : s<n) (h : sortedSep r s x) :
    (winsSep r s x).length = sumDrp chooseSpc r s := by sorry
theorem visits_relabelSep (w v : Walks n) (q : w.Perm v) : visits w = visits v := by sorry
def relabelSep (r : Nat) (p : Times) (a : Block) := (List.range r).map (readSep a ∘ p)
theorem relabel_injSep {p : Times} (hp : permDrp r p) {a b : Block}
    (ha : a.length = r) (hb : b.length = r) (e : relabelSep r p a = relabelSep r p b) :
    a = b := by sorry
theorem relabel_winSep (x y : Nat → Fin n) {p : Times} (hp : permDrp r p)
    (u : (List.range r).map (x ∘ p) = (List.range r).map y)
    {a : Block} (ha : a ∈ winsSep r s x) : relabelSep r p a ∈ winsSep r s y := by sorry
theorem perm_leSep (x y : Nat → Fin n)
    (h : ((List.range r).map x).Perm ((List.range r).map y)) :
    (winsSep r s x).length ≤ (winsSep r s y).length := by sorry
theorem perm_countSep (x y : Nat → Fin n)
    (h : ((List.range r).map x).Perm ((List.range r).map y)) :
    (winsSep r s x).length = (winsSep r s y).length := by sorry
theorem sorted_of_pairwiseSep (a : Block) (sz : a.length = r)
    (b : ∀ x ∈ a, x+s < n) (p : a.Pairwise (fun x y => x+s<y)) :
    sortedSep r s (startsSep n a) := by sorry
theorem ordered_countSep (a b : Block) (hr : 0<r) (hs : s<n)
    (q : a.Perm b) (sz : b.length = r) (z : ∀ x ∈ b, x+s<n)
    (p : b.Pairwise (fun x y => x+s<y)) :
    (winsSep r s (startsSep n a)).length = sumDrp chooseSpc r s := by sorry
theorem exact_countSep (a : Block) (hr : 0<r) (hs : s<n) (ha : a ∈ startsSpc n r s) :
    (winsSep r s (startsSep n a)).length = sumDrp chooseSpc r s := by sorry
end Circle
namespace Circle
def binomialAvg (bin : Nat → Nat → Nat) :=
  ∀ n k, factorial k * bin n k = fallSpc n k
def closeAvg (x y e : Nat) := x ≤ y+e ∧ y ≤ x+e
theorem enlargeAvg {x y e f : Nat} (h : closeAvg x y e) (m : e ≤ f) : closeAvg x y f := by sorry
theorem scaleAvg {x y e : Nat} (h : closeAvg x y e) (k : Nat) :
    closeAvg (k*x) (k*y) (k*e) := by sorry
theorem chainAvg {x y z e f : Nat} (h : closeAvg x y e) (g : closeAvg y z f) :
    closeAvg x z (e+f) := by sorry
theorem factorial_posAvg (k : Nat) : 0 < factorial k := by sorry
theorem fall_posAvg (n k : Nat) (le : k ≤ n) : 0 < fallSpc n k := by sorry
theorem bin_posAvg {bin : Nat → Nat → Nat} (h : binomialAvg bin) (n k : Nat) (le : k ≤ n) :
    0 < bin n k := by sorry
theorem fall_stepAvg (n k : Nat) : fallSpc (n+1) (k+1) = (n+1)*fallSpc n k := by sorry
theorem bin_oneAvg {bin : Nat → Nat → Nat} (h : binomialAvg bin) (r : Nat) (hr : 0 < r) :
    bin (1+r-1) (r-1) = r := by sorry
theorem near_fallAvg (x y m D k : Nat) (u : x ≤ m) (v : y ≤ m)
    (t : ∀ i, i < k → closeAvg (x-i) y D) :
    closeAvg (m*fallSpc x k) (m*y^k) (k*D*m^k) := by sorry
def densityAvg (r : Nat) := 2^(r-1)-r
theorem density_posAvg (r : Nat) (hr : 3 ≤ r) : 0 < densityAvg r := by sorry
def coeffAvg (r : Nat) := (r-1)*r*3^(r-1)
def errorAvg (r n s : Nat) := coeffAvg r*(s+1)*n^(r-1)
theorem near_binAvg {bin : Nat → Nat → Nat} (h : binomialAvg bin) (r n s x y : Nat)
    (u : x ≤ 3*n) (v : y ≤ 3*n)
    (t : ∀ i, i < r-1 → closeAvg (x-i) y (r*(s+1))) :
    closeAvg (n*(factorial (r-1)*bin x (r-1))) (n*y^(r-1)) (errorAvg r n s) := by sorry
def listsCoeffAvg (bin : Nat → Nat → Nat) (r : Nat) :=
  (1 + r + bin r 2) * coeffAvg r
theorem list_estimateAvg {bin : Nat → Nat → Nat} (h : binomialAvg bin)
    (r n s L : Nat) (hr : 3 ≤ r) (hs : s < n)
    (count : L + r*bin (n+s) (r-1) =
      bin (2*n+s-1) (r-1) + bin r 2 * bin (s+1) (r-1)) :
    closeAvg (n*(factorial (r-1)*L)) (n*(densityAvg r*n^(r-1)))
      (listsCoeffAvg bin r * (s+1) * n^(r-1)) := by sorry
def spacedAvg (bin : Nat → Nat → Nat) (r n s : Nat) :=
  factorial (r-1)*bin (n-r*s-1) (r-1)
theorem spaced_estimateAvg {bin : Nat → Nat → Nat} (h : binomialAvg bin)
    (r n s : Nat) (hr : 3 ≤ r) :
    spacedAvg bin r n s ≤ n^(r-1) ∧
    closeAvg (n*spacedAvg bin r n s) (n*n^(r-1)) (errorAvg r n s) := by sorry
theorem clearAvg {x y k n r s : Nat} (hr : 2 ≤ r) (hn : 0 < n)
    (h : closeAvg (n*x) (n*y) (k*(s+1)*n^(r-1))) :
    closeAvg x y (k*(s+1)*n^(r-2)) := by sorry
theorem spaced_zeroAvg {bin : Nat → Nat → Nat} (h : binomialAvg bin)
    (r n s : Nat) (hr : 3 ≤ r) (low : n < r*(s+1)) : spacedAvg bin r n s = 0 := by sorry
theorem sum_estimateAvg {bin : Nat → Nat → Nat} (h : binomialAvg bin)
    (r n s A C T : Nat) (hr : 3 ≤ r) (ub : A ≤ factorial r*C)
    (lo : spacedAvg bin r n s * A ≤ T)
    (hi : T ≤ spacedAvg bin r n s * A +
      (n^(r-1)-spacedAvg bin r n s)*factorial r*C) :
    closeAvg (n*T) (n*(A*n^(r-1))) (factorial r*coeffAvg r*(s+1)*C*n^(r-1)) := by sorry
def rareCoeffAvg (r : Nat) := factorial (r-1)*2^r*3
theorem rare_estimateAvg (r n s L D C : Nat) (hr : 3 ≤ r) (e : D ≤ L)
    (rare : D ≤ 2^r * (3*(s+1)) * n^(r-2)) :
    closeAvg (n*((L-D)*(factorial (r-1)*C))) (n*(L*(factorial (r-1)*C)))
      (rareCoeffAvg r*(s+1)*C*n^(r-1)) := by sorry
def rateAvg (n s K x y a b : Nat) :=
  0 < n ∧ 0 < y ∧ 0 < b ∧ closeAvg (n*(x*b)) (n*(y*a)) (K*(s+1)*y*b)
def leadingAvg (n s C V E x a : Nat) :=
  closeAvg (n*x) (n*(a*V)) (E*(s+1)*C*V)
theorem weakenAvg {n s C V E F x a : Nat} (h : leadingAvg n s C V E x a) (k : E ≤ F) :
    leadingAvg n s C V F x a := by sorry
theorem divisorAvg {n s C V E y b : Nat} (hn : 2*E*(s+1) < n)
    (hc : 0 < C) (hv : 0 < V) (hb : C ≤ b) (g : leadingAvg n s C V E y b) :
    0 < y ∧ C*V ≤ 2*y := by sorry
theorem divideAvg {n s C V E x y a b J : Nat} (hn : 2*E*(s+1) < n)
    (hc : 0 < C) (hv : 0 < V) (hb : C ≤ b) (ha : a ≤ J*C)
    (f : leadingAvg n s C V E x a) (g : leadingAvg n s C V E y b) :
    rateAvg n s (2*(1+J)*E) x y a b := by sorry
def compositionAvg (bin : Nat → Nat → Nat) (r s : Nat) := bin (s+r-1) (r-1)
def typicalAvg (bin : Nat → Nat → Nat) (r s : Nat) :=
  factorial (r-1)*compositionAvg bin r s
def commonAvg (bin : Nat → Nat → Nat) (r : Nat) :=
  listsCoeffAvg bin r + rareCoeffAvg r + factorial r * coeffAvg r
def factorAvg (r : Nat) := factorial r + densityAvg r + 1
def constantAvg (bin : Nat → Nat → Nat) (r : Nat) :=
  2*(1+factorAvg r)*commonAvg bin r
def finiteAvg (bin : Nat → Nat → Nat) (r n s L D A T : Nat) :=
  L + r*bin (n+s) (r-1) = bin (2*n+s-1) (r-1) + bin r 2 * bin (s+1) (r-1) ∧
  D ≤ L ∧ D ≤ 2^r * (3*(s+1)) * n^(r-2) ∧
  compositionAvg bin r s ≤ A ∧ A ≤ factorial r*compositionAvg bin r s ∧
  spacedAvg bin r n s * A ≤ T ∧
  T ≤ spacedAvg bin r n s * A +
    (n^(r-1)-spacedAvg bin r n s)*factorial r*compositionAvg bin r s
theorem finite_estimatesAvg {bin : Nat → Nat → Nat} (h : binomialAvg bin)
    {r n s L D A T : Nat} (hr : 3 ≤ r) (hs : s < n) (f : finiteAvg bin r n s L D A T) :
    let C := compositionAvg bin r s
    let N := typicalAvg bin r s
    let R := leadingAvg n s C (n^(r-1)) (commonAvg bin r)
    R (L*N) (densityAvg r*C) ∧ R ((L-D)*N) (densityAvg r*C) ∧ R T A := by sorry
theorem cancelAvg {n s K x y a b m : Nat} (p : rateAvg n s K (x*m) (y*m) a b) :
    rateAvg n s K x y a b := by sorry
def ratesAvg (bin : Nat → Nat → Nat) (r n s L D A T : Nat) :=
  let N := typicalAvg bin r s
  let HC := densityAvg r*compositionAvg bin r s
  let R := rateAvg n s (constantAvg bin r)
  R (L-D) L 1 1 ∧ R T (L*N) A HC ∧ R ((L-D)*N) T HC A
theorem finite_ratesAvg {bin : Nat → Nat → Nat} (h : binomialAvg bin)
    {r n s L D A T : Nat} (hr : 3 ≤ r) (hs : s < n) (f : finiteAvg bin r n s L D A T)
    (hn : 2*commonAvg bin r*(s+1) < n) :
    ratesAvg bin r n s L D A T := by sorry
def eventuallyAvg (P : Nat → Prop) := ∃ i : Nat, ∀ n, i ≤ n → P n
def smallAvg (s : Nat → Nat) := ∀ M : Nat, eventuallyAvg (fun n => M*s n < n)
theorem thresholdAvg {s : Nat → Nat} (sm : smallAvg s) (M : Nat) :
    eventuallyAvg (fun n => M*(s n+1) < n) := by sorry
theorem at_infinityAvg {bin : Nat → Nat → Nat} (h : binomialAvg bin) {r : Nat} (hr : 3 ≤ r)
    (s L D A T : Nat → Nat) (sm : smallAvg s)
    (f : eventuallyAvg (fun n => finiteAvg bin r n (s n) (L n) (D n) (A n) (T n))) :
    eventuallyAvg (fun n => ratesAvg bin r n (s n) (L n) (D n) (A n) (T n)) := by sorry
def tendsAvg (x y a b : Nat → Nat) :=
  ∀ M : Nat, eventuallyAvg fun n => 0 < y n ∧ 0 < b n ∧
    M*(x n*b n) < M*(y n*a n)+y n*b n ∧
    M*(y n*a n) < M*(x n*b n)+y n*b n
theorem tends_rateAvg {s x y a b : Nat → Nat} {K : Nat} (sm : smallAvg s)
    (p : eventuallyAvg (fun n => rateAvg n (s n) K (x n) (y n) (a n) (b n))) :
    tendsAvg x y a b := by sorry
theorem constant_smallAvg (s : Nat) : smallAvg (fun _ => s) := by sorry
theorem target_cancelAvg {n s K x y a b m : Nat}
    (p : rateAvg n s K x y (a*m) (b*m)) : rateAvg n s K x y a b := by sorry
theorem one_ratesAvg {bin : Nat → Nat → Nat} (h : binomialAvg bin) {r : Nat} (hr : 4 ≤ r)
    {L D T : Nat → Nat}
    (f : eventuallyAvg (fun n => finiteAvg bin r n 1 (L n) (D n) (r*(3*densityAvg r-r)) (T n))) :
    eventuallyAvg fun n =>
      rateAvg n 1 (constantAvg bin r) (T n) (L n*typicalAvg bin r 1)
        (3*densityAvg r-r) (densityAvg r) ∧
      rateAvg n 1 (constantAvg bin r) ((L n-D n)*typicalAvg bin r 1) (T n)
        (densityAvg r) (3*densityAvg r-r) := by sorry
theorem mean_oneAvg {bin : Nat → Nat → Nat} (h : binomialAvg bin) {r : Nat} (hr : 4 ≤ r)
    (L D T : Nat → Nat)
    (f : eventuallyAvg (fun n => finiteAvg bin r n 1 (L n) (D n) (r*(3*densityAvg r-r)) (T n))) :
    tendsAvg T (fun n => L n*typicalAvg bin r 1) (fun _ => 3*densityAvg r-r)
      (fun _ => densityAvg r) := by sorry
theorem half_complementAvg {n s K x y : Nat} (p : rateAvg n s K x y 1 2)
    (le : x ≤ y) : rateAvg n s K (y-x) y 1 2 := by sorry
theorem half_fourAvg {bin : Nat → Nat → Nat} (h : binomialAvg bin)
    (L D T : Nat → Nat)
    (f : eventuallyAvg (fun n => finiteAvg bin 4 n 1 (L n) (D n) 32 (T n)))
    (le : eventuallyAvg (fun n => (L n-D n)*typicalAvg bin 4 1 ≤ T n)) :
    tendsAvg (fun n => T n-(L n-D n)*typicalAvg bin 4 1) T (fun _ => 1) (fun _ => 2) := by sorry
def noSplitAvg {α : Type} (q : α → Bool) (l : List α) := l.filter (fun x => !(q x))
def ordinaryAvg {α : Type} (N : α → Nat) (k : Nat) (l : List α) :=
  (l.filter (fun x => N x == k)).length
theorem complementAvg {α : Type} (q : α → Bool) (N : α → Nat) (l : List α) :
    (l.filter q).length + (noSplitAvg q l).length = l.length ∧
    sigma (l.filter q) N + sigma (noSplitAvg q l) N = sigma l N := by sorry
theorem weightAvg {α : Type} (q : α → Bool) (N : α → Nat) (l : List α) (k : Nat)
    (p : ∀ x ∈ l, q x = false → N x = k) :
    sigma (noSplitAvg q l) N = (l.length-(l.filter q).length)*k ∧
    l.length-(l.filter q).length ≤ ordinaryAvg N k l ∧ ordinaryAvg N k l ≤ l.length := by sorry
def eventsAvg {α : Type} (bin : Nat → Nat → Nat) (r n s A : Nat)
    (q : α → Bool) (N : α → Nat) (l : List α) :=
  let k := typicalAvg bin r s
  let HC := densityAvg r*compositionAvg bin r s
  let R := rateAvg n s (constantAvg bin r)
  R (ordinaryAvg N k l) l.length 1 1 ∧
  R (sigma l N) (l.length*k) A HC ∧
  R (sigma (noSplitAvg q l) N) (sigma l N) HC A
theorem weighted_ratesAvg {α : Type} {bin : Nat → Nat → Nat} (h : binomialAvg bin)
    {r n s A : Nat} (hr : 3 ≤ r) (hs : s < n) (hn : 2*commonAvg bin r*(s+1) < n)
    (q : α → Bool) (N : α → Nat) (l : List α)
    (p : ∀ x ∈ l, q x = false → N x = typicalAvg bin r s)
    (f : finiteAvg bin r n s l.length (l.filter q).length A (sigma l N)) :
    eventsAvg bin r n s A q N l := by sorry
theorem random_lengthsAvg {α : Type} {bin : Nat → Nat → Nat} (h : binomialAvg bin)
    {r : Nat} (hr : 3 ≤ r) (s A : Nat → Nat) (sm : smallAvg s)
    (q : Nat → α → Bool) (N : Nat → α → Nat) (l : Nat → List α)
    (data : eventuallyAvg fun n =>
      (∀ x ∈ l n, q n x = false → N n x = typicalAvg bin r (s n)) ∧
      finiteAvg bin r n (s n) (l n).length ((l n).filter (q n)).length (A n) (sigma (l n) (N n))) :
    eventuallyAvg (fun n => eventsAvg bin r n (s n) (A n) (q n) (N n) (l n)) := by sorry
theorem split_fourAvg {α : Type} {bin : Nat → Nat → Nat} (h : binomialAvg bin)
    (q : Nat → α → Bool) (N : Nat → α → Nat) (l : Nat → List α)
    (data : eventuallyAvg fun n =>
      (∀ x ∈ l n, q n x = false → N n x = typicalAvg bin 4 1) ∧
      finiteAvg bin 4 n 1 (l n).length ((l n).filter (q n)).length 32 (sigma (l n) (N n))) :
    tendsAvg (fun n => sigma ((l n).filter (q n)) (N n))
      (fun n => sigma (l n) (N n)) (fun _ => 1) (fun _ => 2) := by sorry
theorem chooseAvg : binomialAvg chooseSpc := by sorry
theorem site_listAvg (n : Nat) [NeZero n] :
    (List.range n).map (Fin.ofNat n) = List.finRange n := by sorry
theorem sum_sitesAvg {n : Nat} [NeZero n] (f : Nat → Nat) (g : Fin n → Int)
    (e : ∀ i, g (Fin.ofNat n i) = f i) : S g = sigma (List.range n) f := by sorry
theorem sum_flatAvg {α β : Type} (l : List α) (f : α → List β) (g : β → Nat) :
    sigma (l.flatMap f) g = sigma l (fun x => sigma (f x) g) := by sorry
def zipsAvg (n : Nat) [NeZero n] : Block → Block → Walks n
  | x::xs, a::as => (Fin.ofNat n x,a)::zipsAvg n xs as
  | _,_ => []
def indicatorAvg {n : Nat} [NeZero n] (f : Profile n) (a x : Block) :=
  (covered (fun v => f v + visits (zipsAvg n x a) v)).toNat
theorem enumeratedAvg {n : Nat} [NeZero n] (f : Profile n) (a : Block) :
    placements a f = (sigma (wordsSpc n a.length) (indicatorAvg f a) : Int) := by sorry
def placementsAvg (n : Nat) [NeZero n] : Block → Int
  | [] => 0
  | a::as => placements as (arc 0 a : Profile n)
def actualAvg : Nat → Block → Nat
  | 0, _ => 0
  | n+1, a => (placementsAvg (n+1) a).toNat
theorem anchored_sumAvg (n : Nat) [NeZero n] (a : Block) (ha : 0 < a.length) :
    placementsAvg n a =
      (sigma (anchorSpc n a.length) (indicatorAvg (fun _ : Fin n => 0) a) : Int) := by sorry
theorem actual_eqAvg (n : Nat) [NeZero n] (a : Block) (ha : 0 < a.length) :
    (actualAvg n a : Int) = placementsAvg n a := by sorry
theorem zip_walksAvg (n : Nat) [NeZero n] (x a : Block) (e : x.length=a.length) :
    zipsAvg n x a = walksSep a.length (startsSep n x) (readSep a) := by sorry
def successfulAvg (n : Nat) [NeZero n] (x a : Block) :=
  (List.finRange n).all fun v => decide (2 ≤ visits (zipsAvg n x a) v)
theorem filter_winAvg (n : Nat) [NeZero n] (r s : Nat) (x a : Block) (e : x.length=r) :
    a ∈ (admSpc n r s).filter (successfulAvg n x) ↔ a ∈ winsSep r s (startsSep n x) := by sorry
theorem filter_countAvg (n : Nat) [NeZero n] (r s : Nat) (x : Block) (e : x.length=r) :
    ((admSpc n r s).filter (successfulAvg n x)).length =
      (winsSep r s (startsSep n x)).length := by sorry
theorem indicator_countAvg (n : Nat) [NeZero n] (l : List Block) (x : Block) :
    sigma l (fun a => indicatorAvg (fun _ : Fin n => 0) a x) =
      (l.filter (successfulAvg n x)).length := by sorry
theorem words_sizeAvg (n r : Nat) (hr : 0 < r) (x : Block) (hx : x ∈ anchorSpc n r) :
    x.length = r := by sorry
def startsCountAvg (n : Nat) [NeZero n] (r s : Nat) (x : Block) :=
  (winsSep r s (startsSep n x)).length
theorem starts_firstAvg (n : Nat) [NeZero n] (r s : Nat) (hr : 0 < r) :
    sigma (admSpc n r s) (actualAvg n) =
      sigma (anchorSpc n r) (startsCountAvg n r s) := by sorry
theorem aggregateAvg (l k : List Block) (w : Block → Nat) (A U : Nat)
    (dl : l.Nodup) (dk : k.Nodup) (sub : k ⊆ l)
    (ex : ∀ a ∈ k, w a = A) (ub : ∀ a ∈ l, w a ≤ U) :
    k.length*A ≤ sigma l w ∧ sigma l w ≤ k.length*A+(l.length-k.length)*U := by sorry
theorem all_finiteAvg (n r s : Nat) (hr : 3 ≤ r) (hs : s<n) :
    finiteAvg chooseSpc r n s (admSpc n r s).length
      ((admSpc n r s).filter (splitSpc n s)).length (sumDrp chooseSpc r s)
      (sigma (admSpc n r s) (actualAvg n)) := by sorry
theorem expansionsAvg (n r s : Nat) (hr : 3 ≤ r) (hs : s<n) :
    closeAvg (factorial (r-1)*(admSpc n r s).length) (densityAvg r*n^(r-1))
      (listsCoeffAvg chooseSpc r*(s+1)*n^(r-2)) ∧
    closeAvg (startsSpc n r s).length (n^(r-1)) (coeffAvg r*(s+1)*n^(r-2)) := by sorry
def totalAvg (n r s : Nat) := sigma (admSpc n r s) (actualAvg n)
def scaleTotalAvg (n r s : Nat) := (admSpc n r s).length * typicalAvg chooseSpc r s
theorem valid_rangeAvg {s : Nat → Nat} (sm : smallAvg s) :
    eventuallyAvg (fun n => s n < n) := by sorry
theorem first_formulaAvg (r : Nat) (hr : 3 ≤ r) (s : Nat → Nat) (sm : smallAvg s) :
    eventuallyAvg fun n => rateAvg n (s n) (constantAvg chooseSpc r)
      (totalAvg n r (s n)) (scaleTotalAvg n r (s n)) (sumDrp chooseSpc r (s n))
      (densityAvg r*compositionAvg chooseSpc r (s n)) := by sorry
theorem first_limitAvg (r : Nat) (hr : 4 ≤ r) :
    0 < densityAvg r ∧ (3*densityAvg r-r)+r=3*densityAvg r ∧
    tendsAvg (fun n => totalAvg n r 1) (fun n => scaleTotalAvg n r 1)
      (fun _ => 3*densityAvg r-r) (fun _ => densityAvg r) := by sorry
def baselineAvg (r : Nat) :=
  ∀ (n s : Nat) [NeZero n], s<n → ∀ (a : Nat) (as : Block), a::as ∈ admSpc n r s →
    splitSpc n s (a::as) = false →
    placements as (arc (0 : Fin n) a) = (↑(factorial (r-1)*chooseSpc (s+r-1) (r-1)) : Int)
theorem no_splitAvg {r : Nat} (base : baselineAvg r) (n s : Nat) (hr : 3 ≤ r) (hs : s<n)
    (a : Block) (mem : a ∈ admSpc n r s) (no : splitSpc n s a = false) :
    actualAvg n a = typicalAvg chooseSpc r s := by sorry
theorem theorem_threeAvg (r : Nat) (hr : 3 ≤ r) (base : baselineAvg r)
    (s : Nat → Nat) (sm : smallAvg s) :
    eventuallyAvg fun n => eventsAvg chooseSpc r n (s n) (sumDrp chooseSpc r (s n))
      (splitSpc n (s n)) (actualAvg n) (admSpc n r (s n)) := by sorry
theorem joint_countAvg (n : Nat) [NeZero n] (l : List Block) (ne : ∀ a ∈ l, 0 < a.length) :
    tot l (fun a => placements a (fun _ : Fin n => 0)) =
      (↑(n*sigma l (actualAvg n)) : Int) := by sorry
def turnsAvg (n : Nat) (a : Block) :=
  (cuts a).any fun p =>
    !p.1.isEmpty && !p.2.isEmpty && decide (p.1.sum=n ∨ p.1.sum=2*n)
theorem turns_iffAvg (n : Nat) (a : Block) :
    turnsAvg n a ↔ ∃ x y, (x,y) ∈ cuts a ∧ x ≠ [] ∧ y ≠ [] ∧ (x.sum=n ∨ x.sum=2*n) := by sorry
theorem turns_splitAvg (n r : Nat) (a : Block) (hn : 1<n) (m : a ∈ admSpc n r 1) :
    turnsAvg n a = splitSpc n 1 a := by sorry
theorem no_split_fourAvg (n : Nat) (hn : 1<n) (xs : Block) (m : xs ∈ admSpc n 4 1)
    (no : splitSpc n 1 xs = false) : actualAvg n xs = typicalAvg chooseSpc 4 1 := by sorry
theorem second_limitAvg :
    tendsAvg (fun n => sigma ((admSpc n 4 1).filter (splitSpc n 1)) (actualAvg n))
      (fun n => totalAvg n 4 1) (fun _ => 1) (fun _ => 2) := by sorry
theorem abstractAvg :
    tendsAvg (fun n => ((admSpc n 4 1).filter (turnsAvg n)).length)
      (fun n => (admSpc n 4 1).length) (fun _ => 0) (fun _ => 1) ∧
    tendsAvg (fun n => sigma ((admSpc n 4 1).filter (turnsAvg n)) (actualAvg n))
      (fun n => totalAvg n 4 1) (fun _ => 1) (fun _ => 2) := by sorry
end Circle
