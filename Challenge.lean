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
variable {V E : Type} {n : Nat} [NeZero n]
def traceWalk (t h : E → V) : V → List E → V → Prop
  | x, [], y => x=y
  | x, e::es, y => x=t e ∧ traceWalk t h (h e) es y
def gainSum (d : E → Fin n) : List E → Fin n
  | [] => 0
  | e::es => d e + gainSum d es
def respects (t h : E → V) (d : E → Fin n) (f : V → Fin n) :=
  ∀ e, f (h e) = f (t e) + d e
def simpleTest (t h : E → V) (d : E → Fin n) :=
  ∀ (x : V) (w : List E), traceWalk t h x w x →
    (w.map t).Nodup → gainSum d w = 0
def pathsExist (t h : E → V) :=
  ∀ u v, ∃ w, traceWalk t h u w v
def flux (t h : E → V) (xs : List E) (f : V → Int) :=
  tot xs (fun e => f (t e)-f (h e))
def balanced (t h : E → V) (xs : List E) := ∀ f, flux t h xs f = 0
def joined (t h : E → V) (xs : List E) :=
  ∀ P : V → Prop, (∀ e ∈ xs, P (t e) ↔ P (h e)) → ∀ x y, P x → P y
def seenVertex (t : E → V) (x : V) (w : List E) (z : V) :=
  z=x ∨ ∃ e ∈ w, t e=z
def diagramVisits (t : E → V) (b : E → Nat) (f : V → Fin n)
    (xs : List E) (p : Fin n) := tot xs (fun e => arc (f (t e)) (b e) p)
def outCount [DecidableEq V] (t : E → V) (xs : List E) (x : V) :=
  tot xs (fun e => if t e=x then 1 else 0)
def cycleList (t h : E → V) (ws : List (List E)) :=
  ∀ w ∈ ws, w ≠ [] ∧ (w.map t).Nodup ∧ ∃ z, traceWalk t h z w z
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
variable {V E A : Type} {n : Nat} [NeZero n]
noncomputable def markSV (P : Prop) : Int :=
  @ite Int P (Classical.propDecidable P) 1 0
def pinSV (P : (V → Fin n) → Prop) (free : List V) (g f : V → Fin n)
    (keys : List V) :=
  P f ∧ ∀ x ∈ keys, x ∉ free → f x = g x
def linkSV (t h : E → V) (x y : V) := ∃ w, traceWalk t h x w y
def reversesSV (t h : E → V) := ∀ x y, linkSV t h x y → linkSV t h y x
def rootsSV (t h : E → V) (keys : List V) :=
  keys.Nodup ∧ (∀ x ∈ keys, ∀ y ∈ keys, linkSV t h x y → x=y) ∧
    ∀ z, ∃ x ∈ keys, linkSV t h x z
def subsSV : List A → List (List A)
  | [] => [[]]
  | x::xs => subsSV xs ++ (subsSV xs).map (x::·)
abbrev edgesSV (E : Type) (ys : List A) := Sum E ({a // a ∈ ys} × Bool)
def endSV (t : E → V) (u v : A → V) (ys : List A) : edgesSV E ys → V
  | .inl e => t e
  | .inr (a,b) => if b then u a.val else v a.val
def dispSV (d : E → Fin n) (ys : List A) : edgesSV E ys → Fin n
  | .inl e => d e
  | .inr _ => 0
end Circle
namespace Circle
variable {α : Type}
def orbitSpl (p : α → α) (x y : α) :=
  ∀ F : α → Prop, F x → (∀ z, F z → F (p z)) → F y
variable [DecidableEq α]
def swapSpl (i j x : α) := if x=i then j else if x=j then i else x
def spliceSpl (p : α → α) (i j : α) := fun x => swapSpl i j (p x)
def shortSpl (p : α → α) (i j x : α) :=
  ∀ F : α → Prop, F j → (∀ z, p z ≠ i → F (p z) → F z) → F x
variable {n : Nat} [NeZero n]
def switchedSpl (x : α → Fin n) (g : α → Nat) (i j z : α) :=
  if z=i then clk (x i) (x j+Fin.ofNat n (g j))
  else if z=j then clk (x j) (x i+Fin.ofNat n (g i)) else g z
variable {r : Nat}
abbrev matchingSpl (r n : Nat) := (Fin r → Fin n) × (Fin r → Fin r) × (Fin r → Nat)
abbrev markedSpl (r n : Nat) := matchingSpl r n × (Fin r × Fin r)
def admissibleSpl (A : Fin r → Nat) (s : Nat) (anchor : Fin r) (m : matchingSpl r n) :=
  let (x,p,g) := m
  x anchor=0 ∧ ((List.finRange r).map p).Perm (List.finRange r) ∧
  sigma (List.finRange r) g=s ∧
  ∀ z, x z+Fin.ofNat n (A z)=x (p z)+Fin.ofNat n (g (p z))
def contactSpl (m : matchingSpl r n) (t : Fin r × Fin r) :=
  let (x,_,g) := m
  t.1<t.2 ∧ meetsPool (x t.1,g t.1) (x t.2,g t.2)
def externalSpl (m : matchingSpl r n) (t : Fin r × Fin r) :=
  ¬orbitSpl m.2.1 t.1 t.2
def toggleSpl (z : markedSpl r n) : markedSpl r n :=
  let ((x,p,g),i,j) := z
  ((x,spliceSpl p i j,switchedSpl x g i j),i,j)
def enumeratesSpl {β : Type} (xs : List β) (P : β → Prop) :=
  xs.Nodup ∧ ∀ x, x ∈ xs ↔ P x
open scoped Classical in
def feasibleSpl (n : Nat) (A : Fin r → Nat) (s : Nat) (P : Fin r → Prop) :=
  (∃ i, P i) ∧ (∃ j, ¬P j) ∧
  sigma ((List.finRange r).filter (fun z => decide (P z))) A % n +
  sigma ((List.finRange r).filter (fun z => decide (¬P z))) A % n = s
def atMostOneSpl (n : Nat) (A : Fin r → Nat) (s : Nat) :=
  ∀ P Q, feasibleSpl n A s P → feasibleSpl n A s Q →
    ∀ i j, (P i ↔ P j) ↔ (Q i ↔ Q j)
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
variable {n r s : Nat} [NeZero n]
def startsSep (n : Nat) [NeZero n] (a : Block) (i : Nat) := Fin.ofNat n (readSep a i)
def walksSep (r : Nat) (x : Nat → Fin n) (a : Times) : Walks n :=
  (List.range r).map fun i => (x i,a i)
def endSep (x : Nat → Fin n) (a : Times) (i : Nat) := x i + Fin.ofNat n (a i)
def winsSep (r s : Nat) (x : Nat → Fin n) :=
  (weakSpc r (2*n+s)).filter fun a =>
    (a.all fun t => decide (0<t ∧ t<n)) &&
    (List.finRange n).all fun v => decide (2 ≤ visits (walksSep r x (readSep a)) v)
def recoverSep (r : Nat) (x : Nat → Fin n) (p g : Times) :=
  (List.range r).map fun i => (endSep (x ∘ p) g i + inv (x i)).val
def sortedSep (r s : Nat) (x : Nat → Fin n) :=
  (∀ i, i<r → (x i).val + s < n) ∧
  (∀ i j, i<j → j<r → (x i).val + s < (x j).val)
def addFixSep (p : Times) (a : Block) (i : Nat) :=
  readSep a i + (if p i = i then 1 else 0)
def fiberSep (r s : Nat) (x : Nat → Fin n) (p : Times) : List Block :=
  if dropsDrp r p = 2 ∧ fixDrp r p ≤ s then
    (weakSpc r (s-fixDrp r p)).map (fun a => recoverSep r x p (addFixSep p a))
  else []
def relabelSep (r : Nat) (p : Times) (a : Block) := (List.range r).map (readSep a ∘ p)
end Circle
namespace Circle
def binomialAvg (bin : Nat → Nat → Nat) :=
  ∀ n k, factorial k * bin n k = fallSpc n k
def closeAvg (x y e : Nat) := x ≤ y+e ∧ y ≤ x+e
def densityAvg (r : Nat) := 2^(r-1)-r
def coeffAvg (r : Nat) := (r-1)*r*3^(r-1)
def errorAvg (r n s : Nat) := coeffAvg r*(s+1)*n^(r-1)
def listsCoeffAvg (bin : Nat → Nat → Nat) (r : Nat) :=
  (1 + r + bin r 2) * coeffAvg r
def spacedAvg (bin : Nat → Nat → Nat) (r n s : Nat) :=
  factorial (r-1)*bin (n-r*s-1) (r-1)
def rareCoeffAvg (r : Nat) := factorial (r-1)*2^r*3
def rateAvg (n s K x y a b : Nat) :=
  0 < n ∧ 0 < y ∧ 0 < b ∧ closeAvg (n*(x*b)) (n*(y*a)) (K*(s+1)*y*b)
def leadingAvg (n s C V E x a : Nat) :=
  closeAvg (n*x) (n*(a*V)) (E*(s+1)*C*V)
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
def ratesAvg (bin : Nat → Nat → Nat) (r n s L D A T : Nat) :=
  let N := typicalAvg bin r s
  let HC := densityAvg r*compositionAvg bin r s
  let R := rateAvg n s (constantAvg bin r)
  R (L-D) L 1 1 ∧ R T (L*N) A HC ∧ R ((L-D)*N) T HC A
def eventuallyAvg (P : Nat → Prop) := ∃ i : Nat, ∀ n, i ≤ n → P n
def smallAvg (s : Nat → Nat) := ∀ M : Nat, eventuallyAvg (fun n => M*s n < n)
def tendsAvg (x y a b : Nat → Nat) :=
  ∀ M : Nat, eventuallyAvg fun n => 0 < y n ∧ 0 < b n ∧
    M*(x n*b n) < M*(y n*a n)+y n*b n ∧
    M*(y n*a n) < M*(x n*b n)+y n*b n
def noSplitAvg {α : Type} (q : α → Bool) (l : List α) := l.filter (fun x => !(q x))
def ordinaryAvg {α : Type} (N : α → Nat) (k : Nat) (l : List α) :=
  (l.filter (fun x => N x == k)).length
def eventsAvg {α : Type} (bin : Nat → Nat → Nat) (r n s A : Nat)
    (q : α → Bool) (N : α → Nat) (l : List α) :=
  let k := typicalAvg bin r s
  let HC := densityAvg r*compositionAvg bin r s
  let R := rateAvg n s (constantAvg bin r)
  R (ordinaryAvg N k l) l.length 1 1 ∧
  R (sigma l N) (l.length*k) A HC ∧
  R (sigma (noSplitAvg q l) N) (sigma l N) HC A
def zipsAvg (n : Nat) [NeZero n] : Block → Block → Walks n
  | x::xs, a::as => (Fin.ofNat n x,a)::zipsAvg n xs as
  | _,_ => []
def indicatorAvg {n : Nat} [NeZero n] (f : Profile n) (a x : Block) :=
  (covered (fun v => f v + visits (zipsAvg n x a) v)).toNat
def placementsAvg (n : Nat) [NeZero n] : Block → Int
  | [] => 0
  | a::as => placements as (arc 0 a : Profile n)
def actualAvg : Nat → Block → Nat
  | 0, _ => 0
  | n+1, a => (placementsAvg (n+1) a).toNat
def successfulAvg (n : Nat) [NeZero n] (x a : Block) :=
  (List.finRange n).all fun v => decide (2 ≤ visits (zipsAvg n x a) v)
def startsCountAvg (n : Nat) [NeZero n] (r s : Nat) (x : Block) :=
  (winsSep r s (startsSep n x)).length
def totalAvg (n r s : Nat) := sigma (admSpc n r s) (actualAvg n)
def scaleTotalAvg (n r s : Nat) := (admSpc n r s).length * typicalAvg chooseSpc r s
def baselineAvg (r : Nat) :=
  ∀ (n s : Nat) [NeZero n], s<n → ∀ (a : Nat) (as : Block), a::as ∈ admSpc n r s →
    splitSpc n s (a::as) = false →
    placements as (arc (0 : Fin n) a) = (↑(factorial (r-1)*chooseSpc (s+r-1) (r-1)) : Int)
def turnsAvg (n : Nat) (a : Block) :=
  (cuts a).any fun p =>
    !p.1.isEmpty && !p.2.isEmpty && decide (p.1.sum=n ∨ p.1.sum=2*n)
end Circle
namespace Circle
def ordProduct {α β γ : Type} (xs : List α) (ys : List β) (f : α → β → γ) :=
  xs.flatMap fun x => ys.map (f x)
def ordPerm (xs : Block) := schedules (fun _ => 0) xs (List.replicate xs.length 0)
def ordChoose : Nat → Nat → Nat
  | _,0 => 1
  | 0,_+1 => 0
  | t+1,k+1 => ordChoose t k + ordChoose t (k+1)
def ordInc : Block → Block
  | [] => []
  | t::ts => (t+1)::ts
def ordAlloc : Nat → Nat → List Block
  | 0,t => [[t]]
  | k+1,0 => [(List.replicate (k+2) 0)]
  | k+1,t+1 => (ordAlloc k (t+1)).map (0::·) ++ (ordAlloc (k+1) t).map ordInc
def ordWeight (n : Nat) (b : Block) : Nat :=
  factorial (b.length-1) * ordChoose (res n b + (b.length-1)) (b.length-1)
variable {n : Nat} [NeZero n]
def ordMarch (a : Times) : Block → Block → Fin n → Walks n
  | i::ys,g::gs,y =>
    let x := y + inv (Fin.ofNat n g)
    (x,g)::ordMarch a ys gs (x + Fin.ofNat n (a i))
  | _,_,_ => []
def ordLinks (a : Times) : Block → Walks n → Fin n → Fin n → Prop
  | [],[],y,z => y = z
  | i::ys,(x,g)::w,y,z =>
    x + Fin.ofNat n g = y ∧ ordLinks a ys w (x + Fin.ofNat n (a i)) z
  | _,_,_,_ => False
abbrev OrdCycle (n : Nat) := Block × Walks n
def ordBuild (a : Times) (i : Nat) (ys : Block) (p : Fin n × Block) : OrdCycle n :=
  (i::ys,(p.1,p.2.headD 0)::ordMarch a ys p.2.tail (p.1 + Fin.ofNat n (a i)))
def ordCycles (a : Times) (roots : List (Fin n)) : Block → List (OrdCycle n)
  | [] => []
  | i::xs =>
    ordProduct (ordPerm xs)
      (ordProduct roots (ordAlloc xs.length (res n ((i::xs).map a))) Prod.mk)
      (ordBuild a i)
def ordValid (a : Times) (roots : List (Fin n)) : Block → OrdCycle n → Prop
  | i::xs,(j::ys,(x,g)::w) =>
    j=i ∧ ys.Perm xs ∧ x ∈ roots ∧
      ordLinks a ys w (x + Fin.ofNat n (a i)) (x + Fin.ofNat n g)
  | _,_ => False
def ordSets (a : Times) (roots : List (Fin n)) : Blocks → List (List (OrdCycle n))
  | [] => [[]]
  | b::bs => ordProduct (ordCycles a roots b)
      (ordSets a (List.finRange n) bs) List.cons
def ordAll (a : Times) (roots : List (Fin n)) : Blocks → List (OrdCycle n) → Prop
  | [],[] => True
  | b::bs,c::cs => ordValid a roots b c ∧ ordAll a (List.finRange n) bs cs
  | _,_ => False
def ordAmount (cs : List (OrdCycle n)) := sigma cs (fun c => span c.2)
def ordSolutions (n : Nat) [NeZero n] (a : Times) (bs : Blocks) (s : Nat) :=
  if sigma (bs.map (List.map a)) (res n) = s then ordSets a [(0 : Fin n)] bs else []
def ordMatches (n : Nat) [NeZero n] (a : Times) (xs : Block) (s : Nat) :=
  (partitions xs.length xs).flatMap fun bs => ordSolutions n a bs s
def ordRotate : Block → Block
  | [] => []
  | i::ys => ys ++ [i]
def ordReads (f : Times) (w : Nat → Fin n × Nat) (cs : List (OrdCycle n)) :=
  ∀ c ∈ cs, c.1.map f = ordRotate c.1 ∧ c.2 = c.1.map w
def ordAt (a : Times) (f : Times) (w : Nat → Fin n × Nat) (i : Nat) :=
  (w i).1 + Fin.ofNat n (a i) = (w (f i)).1 + Fin.ofNat n (w (f i)).2
def ordRoot (roots : List (Fin n)) (w : Nat → Fin n × Nat) : Block → Prop
  | [] => True
  | i::_ => (w i).1 ∈ roots
def ordLabelled (a : Times) (xs : Block) (s : Nat) (f : Times) (w : Nat → Fin n × Nat) :=
  (xs.map f).Perm xs ∧ sigma xs (fun i => (w i).2) = s ∧
    ordRoot [0] w xs ∧ ∀ i ∈ xs, ordAt a f w i
def ordPlacement (a : Times) (xs : Block) (A : Nat → Fin n) :=
  xs.map (fun i => (A i,a i))
variable {r s : Nat}
def ordF (b : Nat → Fin r) (m : matchingSpl r n) : Times := fun j => (m.2.1 (b j)).val
def ordW (b : Nat → Fin r) (m : matchingSpl r n) := fun j => (m.1 (b j),m.2.2 (b j))
def ordReanchor (i : Fin r) (m : matchingSpl r n) : matchingSpl r n :=
  (fun j => m.1 j + inv (m.1 i), m.2)
end Circle
namespace Circle
abbrev AvdEq := Nat × Nat × Nat
def avdOffset (e g : Times) (i j u : Nat) :=
  u < g j ∨ (u = g j ∧ e i < e j)
def avdRow (e g : Times) (j : Nat) (xs : List Nat) : List AvdEq :=
  xs.flatMap (fun i =>
    (List.range (g j + if e i < e j then 1 else 0)).map (fun u => (i,j,u)))
def avdList (e g : Times) : List Nat → List AvdEq
  | [] => []
  | j :: xs => avdRow e g j xs ++ avdList e g xs
def avdPrior (d e : Times) (i j : Nat) :=
  d i < d j ∨ (d i = d j ∧ e i < e j)
variable {n : Nat} [NeZero n]
def avdEnd (A : Nat → Fin n) (g : Times) (i : Nat) := A i + Fin.ofNat n (g i)
def avdHit (A : Nat → Fin n) (g : Times) (q : AvdEq) :=
  avdEnd A g q.1 = A q.2.1 + Fin.ofNat n q.2.2
def avdFree (xs : List Nat) (A : Nat → Fin n) (e g : Times) :=
  ∀ q ∈ avdList e g xs, ¬ avdHit A g q
def avdWalk (ys : List Nat) (A : Nat → Fin n) (g : Times) : Walks n :=
  ys.map (fun i => (A i,g i))
def avdMatch (xs : List Nat) (A E : Nat → Fin n) (s : Nat) (e g : Times) :=
  (xs.map e).Perm xs ∧ (xs.map g).sum = s ∧ ∀ i ∈ xs, avdEnd A g i = E (e i)
def avdRead (xs : Block) (i : Nat) : Nat := xs[i]?.getD 0
def avdCandidates (k s : Nat) : List (Block × Block) :=
  ordProduct (ordPerm (List.range (k+1))) (ordAlloc k s) Prod.mk
def avdForbidden (k : Nat) (q : Block × Block) :=
  avdList (avdRead q.1) (avdRead q.2) (List.range (k+1))
end Circle
namespace Circle
variable {n r s : Nat} [NeZero n]
def wordsUspl (n : Nat) : Nat → List (List (Fin n))
  | 0 => [[]]
  | k+1 => ordProduct (List.finRange n) (wordsUspl n k) List.cons
def anchorUspl (n : Nat) [NeZero n] (r : Nat) :=
  (wordsUspl n (r-1)).map (0 :: ·)
def siteUspl (x : List (Fin n)) (i : Nat) : Fin n := x[i]?.getD 0
def readsUspl (x : List (Fin n)) (cs : List (OrdCycle n)) :=
  ∃ f g : Times, ordReads f (fun i => (siteUspl x i,g i)) cs
end Circle
namespace Circle
theorem baseline_all (r : Nat) (hr : 3 ≤ r) : baselineAvg r := by sorry
theorem typical_mean (r : Nat) (hr : 3 ≤ r) (s : Nat → Nat) (sm : smallAvg s) :
    eventuallyAvg fun n => eventsAvg chooseSpc r n (s n) (sumDrp chooseSpc r (s n))
      (splitSpc n (s n)) (actualAvg n) (admSpc n r (s n)) := by sorry
end Circle
