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
variable {n : Nat} [NeZero n]
def crsBridge (a : Times) (xs : Block) (w g : Walks n) (p q : Fin n) :=
  w.map Prod.snd = xs.map a ∧ w.map Prod.fst = g.map Prod.fst ∧
    p :: ends w = ends g ++ [q]
def crsSum : List (Fin n) → Fin n
  | [] => 0
  | x::xs => x+crsSum xs
def crsRaw (n s : Nat) [NeZero n] (a : Times) (xs : Block) :=
  ∃ (ys : Block) (w g : Walks n) (p : Fin n), ys.Perm xs ∧ crsBridge a ys w g p p ∧
    span g = s ∧ 2 ≤ totalMeet g
def crsSplits (n s : Nat) (a : Times) (i : Nat) (xs : Block) :=
  (cuts xs).filter fun p =>
    !p.2.isEmpty && (sigma (i::p.1) a%n + sigma p.2 a%n == s)
def crsMove (t : Fin n) (p : Fin n × Nat) := (t+p.1,p.2)
def crsWalk (x : Nat → Fin n) (a : Times) (xs : Block) : Walks n :=
  xs.map fun i => (x i,a i)
def crsEnds (x : Nat → Fin n) (a : Times) (i : Nat) := x i + Fin.ofNat n (a i)
def crsCycle (xs : Block) (s : Nat) (a : Times) (x : Nat → Fin n) (g π : Times) :=
  (xs.map π).Perm xs ∧
    (∃ (j : Nat) (ys : Block), (j::ys).Perm xs ∧ (j::ys).map π = ys ++ [j]) ∧
    (∀ i ∈ xs, crsEnds x a i = crsEnds x g (π i)) ∧ sigma xs g = s
def crsOrdered (a : Times) (x : Nat → Fin n) (r : Fin n) (ys : Block) :=
  ys.Pairwise fun i j =>
    let u := clk r (crsEnds x a i)
    let v := clk r (crsEnds x a j)
    u < v ∨ (u = v ∧ i ≤ j)
def crsStrict (a : Times) (xs ys : Block) (x : Nat → Fin n) (π : Times) (r : Fin n) :=
  let b := clk r ∘ x
  let ts := (ends (crsWalk x a ys)).map (clk r)
  let L := (schedules b xs ts).length
  let k := (rooms b xs 0 ts).sum
  ys.map π ∈ schedules b xs ts ∧ 2 ≤ k ∧ 2*(L-1) < L*k
def crsMarks {r : Nat} (f : Fin r → Fin n × Nat) :
    List (Fin r) → List (Fin r × Fin r)
  | [] => []
  | i::xs =>
    ((xs.filter (fun j => offsetYes (f i).1 (f j).1 (f i).2 (f j).2 == 1)).map
      (fun j => (i,j))) ++ crsMarks f xs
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
theorem intAdd {α : Type} (l : List α) (f g : α → Nat) :
    sigma l (fun x => f x + g x) = sigma l f + sigma l g := by sorry
theorem intConst {α : Type} (l : List α) (u : Nat) :
    sigma l (fun _ => u) = l.length*u := by sorry
theorem intSwap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    sigma xs (fun x => sigma ys (f x)) = sigma ys (fun y => sigma xs (fun x => f x y)) := by sorry
theorem intFlat {α β : Type} (xs : List α) (f : α → List β) (g : β → Nat) :
    sigma (xs.flatMap f) g = sigma xs (fun x => sigma (f x) g) := by sorry
theorem intProd {α β γ : Type} (xs : List α) (ys : List β) (f : α → β → γ) (g : γ → Nat) :
    sigma (ordProduct xs ys f) g = sigma xs (fun x => sigma ys (fun y => g (f x y))) := by sorry
theorem intCongr {α : Type} {xs : List α} {f g : α → Nat} (h : ∀ x ∈ xs, f x = g x) :
    sigma xs f=sigma xs g := by sorry
theorem intTimes {α : Type} (l : List α) (f : α → Nat) (u : Nat)
    (h : ∀ x ∈ l, f x=u) : sigma l f = l.length*u := by sorry
variable {n : Nat} [NeZero n]
def intHit (p q : Fin n × Nat) := (offsetYes p.1 q.1 p.2 q.2).toNat
def intPair (w v : Walks n) := sigma w (fun p => sigma v (intHit p))
def intOuter : List (OrdCycle n) → Nat
  | [] => 0
  | c::cs => sigma cs (fun d => intPair c.2 d.2) + intOuter cs
def intShift (t : Fin n) (p : Fin n × Nat) := (p.1+t,p.2)
theorem intTranslate (p q : Fin n × Nat) (h : p.2+q.2<n) :
    sigma (List.finRange n) (fun t => intHit p (intShift t q)) = p.2+q.2+1 := by sorry
theorem intOneMove (p : Fin n × Nat) (v : Walks n) (h : p.2+span v<n) :
    sigma (List.finRange n) (fun t => sigma (v.map (intShift t)) (intHit p)) =
    (p.2+1)*v.length+span v := by sorry
theorem intPairMove (w v : Walks n) (h : span w + span v < n) :
    sigma (List.finRange n) (fun t => intPair w (v.map (intShift t))) =
      (w.length+span w)*v.length+w.length*span v := by sorry
theorem intMarch (a : Times) (xs gs : Block) (x t : Fin n) :
    ordMarch a xs gs (x+t) = (ordMarch a xs gs x).map (intShift t) := by sorry
theorem intBuild (a : Times) (i : Nat) (ys gs : Block) (t : Fin n) :
    (ordBuild a i ys (t,gs)).2 = (ordBuild a i ys (0,gs)).2.map (intShift t) := by sorry
def intKernel (n : Nat) (d k : Nat) (b : Block) :=
  (d+k)*b.length+d*res n b
theorem intCycle (w : Walks n) (a : Times) (b : Block) (ne : b ≠ [])
    (h : span w+res n (b.map a)<n) :
    sigma (ordCycles a (List.finRange n) b) (fun c => intPair w c.2) =
      ordWeight n (b.map a)*intKernel n w.length (span w) (b.map a) := by sorry
theorem intBox {α β : Type} (X : List α) (Y : List β)
    (f : α → Nat) (g : β → Nat) (z : Nat) :
    z * sigma X (fun x => sigma Y (fun y => f x+g y)) =
      (z*sigma X f)*Y.length+X.length*(z*sigma Y g) := by sorry
theorem intAllCycles (a : Times) (bs : Blocks) (w : Walks n)
    (hb : ∀ b∈bs, b≠[]) (h : span w + sigma (bs.map (List.map a)) (res n)<n) :
    n * sigma (ordSets a (List.finRange n) bs)
      (fun cs => sigma cs (fun c => intPair w c.2)) =
    (ordSets a (List.finRange n) bs).length *
      sigma (bs.map (List.map a)) (intKernel n w.length (span w)) := by sorry
theorem intSumSets (a : Times) (roots : List (Fin n)) (bs : Blocks)
    (hb : ∀ b∈bs, b≠[]) (h : sigma (bs.map (List.map a)) (res n)<n) :
    n * sigma (ordSets a roots bs) intOuter =
      (ordSets a roots bs).length * pairSum n (bs.map (List.map a)) := by sorry
theorem intSolutions (a : Times) (bs : Blocks) (s : Nat) (hs : s<n)
    (hb : ∀ b ∈ bs, b ≠ []) :
    sigma (ordSolutions n a bs s) intOuter =
      (unscaled n (ordWeight n) s (bs.map (List.map a))).2 := by sorry
theorem intMatches (a : Times) (xs : Block) (s : Nat) (hs : s<n) :
    sigma (ordMatches n a xs s) intOuter =
      (sumPairs (partitions (xs.map a).length (xs.map a))
        (unscaled n (ordWeight n) s)).2 := by sorry
def intSquare {α : Type} (xs : List α) (f : α → α → Nat) :=
  sigma xs (fun x => sigma xs (f x))
theorem intAppend {α : Type} (xs ys : List α) (f : α → α → Nat) :
    intSquare (xs ++ ys) f = intSquare xs f + intSquare ys f +
      sigma xs (fun i => sigma ys (fun j => f i j + f j i)) := by sorry
theorem intSquare_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (f : α → α → Nat) :
    intSquare xs f=intSquare ys f := by sorry
theorem intSquare_map {α β : Type} (xs : List α) (f : β → β → Nat) (g : α → β) :
    intSquare (xs.map g) f = intSquare xs (fun x y => f (g x) (g y)) := by sorry
theorem intSquare_zero {α : Type} (xs : List α) (f : α → α → Nat)
    (z : ∀ i ∈ xs, ∀ j ∈ xs, f i j=0) : intSquare xs f=0 := by sorry
theorem intSquare_blocks (cs : List (OrdCycle n)) (f : Nat → Nat → Nat)
    (w : Nat → Fin n × Nat) (nd : (cs.flatMap Prod.fst).Nodup)
    (values : ∀ c∈cs, c.2=c.1.map w)
    (inside : ∀ c∈cs, ∀ i∈c.1, ∀ j∈c.1, f i j=0)
    (across : ∀ c∈cs, ∀ d∈cs, c≠d → ∀ i∈c.1, ∀ j∈d.1,
      f i j + f j i = intHit (w i) (w j)) :
    intSquare (cs.flatMap Prod.fst) f = intOuter cs := by sorry
theorem intFlag_count {α : Type} (l : List α) (p : α → Bool) :
    sigma l (fun x => if p x then 1 else 0) = (l.filter p).length := by sorry
theorem intMark_count {α : Type} (xs : List α)
    (nd : xs.Nodup) (all : ∀ i, i∈xs) (p : α × α → Bool)
    (l : List (α × α)) (d : l.Nodup) (spec : ∀ t, t∈l ↔ p t = true) :
    intSquare xs (fun i j => if p (i,j) then 1 else 0) = l.length := by sorry
variable {r : Nat}
theorem intMark_value (p : Fin r × Fin r → Bool) (m : matchingSpl r n)
    (spec : ∀ t, p t=true ↔ contactSpl m t ∧ externalSpl m t)
    (small : sigma (List.finRange r) m.2.2<n) (i j : Fin r)
    (u : ¬orbitSpl m.2.1 i j) (v : ¬orbitSpl m.2.1 j i) :
    (if p (i,j) then 1 else 0) + (if p (j,i) then 1 else 0) =
      intHit (m.1 i,m.2.2 i) (m.1 j,m.2.2 j) := by sorry
open scoped Classical in
theorem intOuter_count (b : Nat → Fin r) (e : ∀ i : Fin r, b i.val=i)
    (m : matchingSpl r n) (small : sigma (List.finRange r) m.2.2<n)
    (cs : List (OrdCycle n)) (perm : (cs.flatMap Prod.fst).Perm (List.range r))
    (d : ordReads (ordF b m) (ordW b m) cs)
    (ts : List (Fin r × Fin r)) (spec : enumeratesSpl ts (contactSpl m)) :
    ((ts.filter (fun t => decide (externalSpl m t))).length) = intOuter cs := by sorry
open scoped Classical in
theorem intD_exact (A : Fin r → Nat) (s : Nat) (hs : s<n) (anchor : Fin r)
    (ms : List (matchingSpl r n)) (cs : matchingSpl r n → List (Fin r × Fin r))
    (e : enumeratesSpl ms (admissibleSpl A s anchor))
    (h : ∀ m ∈ ms, enumeratesSpl (cs m) (contactSpl m)) :
    sigma ms (fun m => ((cs m).filter (fun t => decide (externalSpl m t))).length) =
      (sumPairs (partitions r ((List.finRange r).map A)) (unscaled n (ordWeight n) s)).2 := by sorry
theorem intMarked_exact (A : Fin r → Nat) (s : Nat) (hs : s<n) (anchor : Fin r)
    (ms : List (matchingSpl r n)) (cs : matchingSpl r n → List (Fin r × Fin r))
    (e : enumeratesSpl ms (admissibleSpl A s anchor))
    (h : ∀ m ∈ ms, enumeratesSpl (cs m) (contactSpl m)) :
    sigma ms (fun m => (cs m).length) =
      2 * (sumPairs (partitions r ((List.finRange r).map A)) (unscaled n (ordWeight n) s)).2 := by sorry
end Circle
namespace Circle
variable {α β : Type} {r n : Nat}
theorem assignFib [DecidableEq α] (l : List α) (nd : l.Nodup) (k : List β) (b : β)
    (e : l.length=k.length) : ∃ f : α → β, l.map f=k := by sorry
theorem pointFib {l : List α} {f g : α → β} (h : l.map f=l.map g)
    (x : α) (m : x ∈ l) : f x=g x := by sorry
def drawFib (x : Fin r → Fin n) (g : Fin r → Nat) (l : List (Fin r)) : Walks n :=
  l.map (fun i => (x i,g i))
theorem draw_dataFib (x : Fin r → Fin n) (g : Fin r → Nat) (l : List (Fin r)) :
    (drawFib x g l).map Prod.fst=l.map x ∧ span (drawFib x g l)=sigma l g := by sorry
theorem lengthsFib (x : Fin r → Fin n) (l : List (Fin r)) (nd : l.Nodup)
    (w : Walks n) (e : w.map Prod.fst=l.map x) : ∃ g, w=drawFib x g l := by sorry
variable [NeZero n]
def endFib (x : Fin r → Fin n) (A : Fin r → Nat) (i : Fin r) := x i+Fin.ofNat n (A i)
def successFib (A : Fin r → Nat) (anchor : Fin r) (x : Fin r → Fin n) :=
  x anchor=0 ∧ ∀ v, 2 ≤ visits (drawFib x A (List.finRange r)) v
theorem endsFib (x : Fin r → Fin n) (g : Fin r → Nat) (l : List (Fin r)) :
    ends (drawFib x g l)=l.map (endFib x g) := by sorry
theorem decodeFib (A : Fin r → Nat) (s : Nat) (anchor : Fin r) (x : Fin r → Fin n)
    (a : x anchor=0) (l y : List (Fin r)) (u : l.Perm (List.finRange r))
    (v : y.Perm (List.finRange r)) (w : Walks n)
    (st : w.map Prod.fst=y.map x) (en : ends w=l.map (endFib x A)) (sl : span w=s) :
    ∃ p g, admissibleSpl A s anchor (x,p,g) ∧ l.map p=y := by sorry
theorem encodeFib (A : Fin r → Nat) (s : Nat) (anchor : Fin r) (x : Fin r → Fin n)
    (p : Fin r → Fin r) (g : Fin r → Nat) (m : admissibleSpl A s anchor (x,p,g))
    (l : List (Fin r)) (u : l.Perm (List.finRange r)) :
    let y := l.map p
    y.Perm (List.finRange r) ∧ ends (drawFib x g y)=l.map (endFib x A) ∧
      span (drawFib x g y)=s := by sorry
theorem success_iffFib (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (massA : sigma (List.finRange r) A=2*n+s) (anchor : Fin r) (x : Fin r → Fin n) :
    successFib A anchor x ↔ ∃ p g, admissibleSpl A s anchor (x,p,g) := by sorry
theorem place_listFib (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (massA : sigma (List.finRange r) A=2*n+s) (anchor : Fin r) :
    ∃ xs : List (Fin r → Fin n), enumeratesSpl xs (successFib A anchor) := by sorry
def orderFib (i j : Fin r) := if i<j then (i,j) else (j,i)
omit [NeZero n] in
theorem order_injFib (i j k : Fin r) (h : orderFib i j=orderFib i k) : j=k := by sorry
open scoped Classical in
noncomputable def pairsFib (x : Fin r → Fin n) (g : Fin r → Nat) :
    List (Fin r) → List (Fin r × Fin r)
  | [] => []
  | i::l => ((l.filter (fun j => decide (meetsPool (x i,g i) (x j,g j)))).map
      (orderFib i)) ++ pairsFib x g l
theorem pairs_okFib (x : Fin r → Fin n) (p : Fin r → Fin r) (g : Fin r → Nat)
    (l : List (Fin r)) (nd : l.Nodup) :
    enumeratesSpl (pairsFib x g l) (fun t => t.1∈l ∧ t.2∈l ∧ contactSpl (x,p,g) t) := by sorry
theorem pairs_sizeFib (x : Fin r → Fin n) (g : Fin r → Nat)
    (l : List (Fin r)) (nd : l.Nodup) (sl : sigma (List.finRange r) g<n) :
    (pairsFib x g l).length=totalMeet (drawFib x g l) := by sorry
theorem contact_sizeFib (x : Fin r → Fin n) (p : Fin r → Fin r) (g : Fin r → Nat)
    (l : List (Fin r)) (v : l.Perm (List.finRange r)) (sl : sigma (List.finRange r) g<n)
    (c : List (Fin r × Fin r)) (h : enumeratesSpl c (contactSpl (x,p,g))) :
    c.length=totalMeet (drawFib x g l) := by sorry
theorem sortedFib (B : Fin r → Fin n) (c : Fin n) :
    ∃ l : List (Fin r), l.Perm (List.finRange r) ∧ orderedD ((l.map B).map (clk c)) := by sorry
def codeFib (l : List (Fin r)) (m : matchingSpl r n) := (l.map m.2.1).map Fin.val
theorem code_injFib (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (anchor : Fin r) (x : Fin r → Fin n) (l : List (Fin r)) (u : l.Perm (List.finRange r))
    (m k : matchingSpl r n) (a : m.1=x ∧ admissibleSpl A s anchor m)
    (b : k.1=x ∧ admissibleSpl A s anchor k) (e : codeFib l m=codeFib l k) : m=k := by sorry
def extendFib (x : Fin r → Fin n) (i : Nat) := if h : i<r then x ⟨i,h⟩ else 0
theorem labelsFib (x : Fin r → Fin n) (l : List (Fin r)) :
    (l.map Fin.val).map (extendFib x)=l.map x := by sorry
theorem vacancyFib (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (anchor : Fin r) (x : Fin r → Fin n) (ok : ∃ p g, admissibleSpl A s anchor (x,p,g)) :
    ∃ c : Fin n, ∀ (p : Fin r → Fin r) (g : Fin r → Nat),
      admissibleSpl A s anchor (x,p,g) → ∀ l : List (Fin r), l.Perm (List.finRange r) →
      ∀ t ∈ drawFib x g (l.map p), clk c t.1 + t.2<n := by sorry
theorem readsFib (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (anchor : Fin r) (x : Fin r → Fin n) (p : Fin r → Fin r) (g : Fin r → Nat)
    (m : admissibleSpl A s anchor (x,p,g)) (l : List (Fin r)) (u : l.Perm (List.finRange r))
    (c : Fin n) (d : ∀ t ∈ drawFib x g (l.map p), clk c t.1+t.2<n)
    (o : orderedD ((l.map (endFib x A)).map (clk c)))
    (cs : List (Fin r × Fin r)) (e : enumeratesSpl cs (contactSpl (x,p,g))) :
    let a := clk c ∘ extendFib x
    let xs := (List.finRange r).map Fin.val
    let ts := (l.map (endFib x A)).map (clk c)
    let ys := codeFib l (x,p,g)
    ys ∈ schedules a xs ts ∧ cs.length=(rooms a xs 0 ts).sum ∧
    sigma xs a+s=ts.sum := by sorry
theorem schedule_liftFib (A : Fin r → Nat) (s : Nat)
    (anchor : Fin r) (x : Fin r → Fin n) (a : x anchor=0)
    (l : List (Fin r)) (u : l.Perm (List.finRange r)) (c : Fin n)
    (cost : sigma ((List.finRange r).map Fin.val) (clk c ∘ extendFib x)+s=
      ((l.map (endFib x A)).map (clk c)).sum)
    (ys : List Nat) (h : ys ∈ schedules (clk c ∘ extendFib x)
      ((List.finRange r).map Fin.val) ((l.map (endFib x A)).map (clk c))) :
    ∃ m : matchingSpl r n, (m.1=x ∧ admissibleSpl A s anchor m) ∧ codeFib l m=ys := by sorry
theorem pool_fibreFib (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (anchor : Fin r) (x : Fin r → Fin n) (ok : ∃ p g, admissibleSpl A s anchor (x,p,g))
    (ms : List (matchingSpl r n))
    (e : enumeratesSpl ms (fun m => m.1=x ∧ admissibleSpl A s anchor m)) :
    ∃ l : List Nat, ms.length=multiplicity l ∧
      ∀ m∈ms, ∀ cs, enumeratesSpl cs (contactSpl m) → cs.length=l.sum := by sorry
omit [NeZero n] in
theorem mult_posFib (l : List Nat) : 0<multiplicity l := by sorry
omit [NeZero n] in
theorem mult_zeroFib (l : List Nat) : multiplicity l=1 ↔ l.sum=0 := by sorry
omit [NeZero n] in
theorem sigma_constFib (l : List α) (f : α → Nat) (c : Nat)
    (h : ∀ x∈l, f x=c) : sigma l f=l.length*c := by sorry
omit [NeZero n] in
theorem productsFib (l : List α) (f : α → Nat) (ds : List Nat)
    (h : l.length=multiplicity ds) (u : ∀ x∈l, f x=ds.sum) :
    1≤l.length ∧ 2*l.length ≤ 2+sigma l f ∧
    (1=l.length ↔ ∀ x∈l, f x=0) ∧ (2*l.length = 2+sigma l f ↔ ∀ x∈l, f x≤1) := by sorry
omit [NeZero n] in
theorem partitionFib (xs : List α) (ms : List β) (p : β → α)
    (f : α → List β) (dx : xs.Nodup) (dm : ms.Nodup)
    (full : ∀ m ∈ ms, p m ∈ xs)
    (parts : ∀ x∈xs, enumeratesSpl (f x) (fun m => m∈ms ∧ p m=x)) :
    (xs.flatMap f).Perm ms := by sorry
omit [NeZero n] in
theorem aggregateFib (xs : List α) (f : α → List β) (k : β → Nat)
    (h : ∀ x∈xs, ∃ ds : List Nat, (f x).length=multiplicity ds ∧
      ∀ m∈f x, k m=ds.sum) :
    let ms := xs.flatMap f
    xs.length ≤ ms.length ∧ 2*ms.length ≤ 2*xs.length+sigma ms k ∧
    (xs.length=ms.length ↔ ∀ m∈ms, k m=0) ∧
    (2*ms.length=2*xs.length+sigma ms k ↔ ∀ m∈ms, k m≤1) := by sorry
theorem decomposeFib (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (massA : sigma (List.finRange r) A=2*n+s) (anchor : Fin r)
    (xs : List (Fin r → Fin n)) (ms : List (matchingSpl r n))
    (cs : matchingSpl r n → List (Fin r × Fin r))
    (dx : enumeratesSpl xs (successFib A anchor))
    (dm : enumeratesSpl ms (admissibleSpl A s anchor))
    (dc : ∀ m∈ms, enumeratesSpl (cs m) (contactSpl m)) :
    ∃ f : (Fin r → Fin n) → List (matchingSpl r n), (xs.flatMap f).Perm ms ∧
      ∀ x∈xs, enumeratesSpl (f x) (fun m => m.1=x ∧ admissibleSpl A s anchor m) ∧
      ∃ ds : List Nat, (f x).length=multiplicity ds ∧ ∀ m∈f x, (cs m).length=ds.sum := by sorry
open scoped Classical in
noncomputable def externalCountFib (ms : List (matchingSpl r n))
    (cs : matchingSpl r n → List (Fin r × Fin r)) :=
  sigma ms (fun m => ((cs m).filter (fun t => decide (externalSpl m t))).length)
theorem boundsFib (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (massA : sigma (List.finRange r) A=2*n+s) (anchor : Fin r)
    (xs : List (Fin r → Fin n)) (ms : List (matchingSpl r n))
    (cs : matchingSpl r n → List (Fin r × Fin r))
    (dx : enumeratesSpl xs (successFib A anchor))
    (dm : enumeratesSpl ms (admissibleSpl A s anchor))
    (dc : ∀ m∈ms, enumeratesSpl (cs m) (contactSpl m)) :
    let N := xs.length
    let M := ms.length
    let D := externalCountFib ms cs
    M≤N+D ∧ N≤M ∧
    (N=M ↔ ∀ m∈ms, (cs m).length=0) ∧
    (M=N+D ↔ ∀ m∈ms, (cs m).length≤1) := by sorry
theorem equalityFib (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (massA : sigma (List.finRange r) A=2*n+s) (anchor : Fin r)
    (xs : List (Fin r → Fin n)) (ms : List (matchingSpl r n))
    (cs : matchingSpl r n → List (Fin r × Fin r))
    (dx : enumeratesSpl xs (successFib A anchor))
    (dm : enumeratesSpl ms (admissibleSpl A s anchor))
    (dc : ∀ m∈ms, enumeratesSpl (cs m) (contactSpl m)) :
    ((¬∃ P, feasibleSpl n A s P) → xs.length=ms.length) ∧
    (atMostOneSpl n A s → ms.length=xs.length+externalCountFib ms cs) := by sorry
end Circle
namespace Circle
variable {r n s : Nat}
def splitCountSh (n s : Nat) (A : Fin r → Nat) :=
  ((partitions r ((List.finRange r).map A)).filter
    (fun bs => bs.length == 2 && sigma bs (res n) == s)).length
def extendSh (A : Fin r → Nat) (i : Nat) := if h : i<r then A ⟨i,h⟩ else 0
theorem rangeSh (hr : 0<r) : ∃ l, List.range r=0::l := by sorry
theorem countSh (A : Fin r → Nat) (l : Block) (e : List.range r=0::l) :
    splitCountSh n s A=(crsSplits n s (extendSh A) 0 l).length := by sorry
theorem orientSh (A : Fin r → Nat) (P : Fin r → Prop) (h : feasibleSpl n A s P)
    (j : Fin r) : feasibleSpl n A s (fun x => (P x ↔ P j)) := by sorry
theorem sideSh (A : Fin r → Nat) (P : Fin r → Prop) (h : feasibleSpl n A s P)
    (hr : 0<r) (l : Block) (e : List.range r=0::l) :
    ∃ p ∈ crsSplits n s (extendSh A) 0 l,
      ∀ x : Fin r, x.val ∈ 0::p.1 ↔ (P x ↔ P ⟨0,hr⟩) := by sorry
theorem smallSh (A : Fin r → Nat) (hr : 0<r) :
    (splitCountSh n s A=0 → ¬∃ P, feasibleSpl n A s P) ∧
    (splitCountSh n s A≤1 → atMostOneSpl n A s) := by sorry
variable [NeZero n]
theorem cycleSh (a : Times) (i : Nat) (l : Block) (roots : List (Fin n)) (z : 0∈roots) :
    ∃ c, c∈ordCycles a roots (i::l) ∧
      ∀ w : Nat → Fin n × Nat, c.2=c.1.map w → (w i).1=0 := by sorry
theorem firstSh (a : Times) (l : Block) (e : List.range r=0::l)
    (hr : 0<r) (hs : s<n) (q : 0<(crsSplits n s a 0 l).length) :
    ∃ m : matchingSpl r n, admissibleSpl (a ∘ Fin.val) s ⟨0,hr⟩ m ∧ ∃ t, contactSpl m t := by sorry
theorem oneSh (A : Fin r → Nat) (anchor : Fin r) (hs : s<n)
    (q : 0<splitCountSh n s A) :
    ∃ m : matchingSpl r n, admissibleSpl A s anchor m ∧ ∃ t, contactSpl m t := by sorry
theorem twoSh (A : Fin r → Nat) (anchor : Fin r) (hs : s<n)
    (mass : sigma (List.finRange r) A=2*n+s) (q : 2≤splitCountSh n s A) :
    ∃ m : matchingSpl r n, admissibleSpl A s anchor m ∧
      ∃ t u, t≠u ∧ contactSpl m t ∧ contactSpl m u := by sorry
theorem sharpSh (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (massA : sigma (List.finRange r) A=2*n+s) (anchor : Fin r)
    (xs : List (Fin r → Fin n)) (ms : List (matchingSpl r n))
    (cs : matchingSpl r n → List (Fin r × Fin r))
    (dx : enumeratesSpl xs (successFib A anchor))
    (dm : enumeratesSpl ms (admissibleSpl A s anchor))
    (dc : ∀ m∈ms, enumeratesSpl (cs m) (contactSpl m)) :
    let N := xs.length
    let M := ms.length
    let D := externalCountFib ms cs
    let q := splitCountSh n s A
    M≤N+D ∧ N≤M ∧ (N=M ↔ q=0) ∧ (M=N+D ↔ q≤1) := by sorry
def sumsSh (n s : Nat) (A : Fin r → Nat) :=
  sumPairs (partitions r ((List.finRange r).map A)) (unscaled n (ordWeight n) s)
theorem boundsSh (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (massA : sigma (List.finRange r) A=2*n+s) (anchor : Fin r)
    (xs : List (Fin r → Fin n)) (dx : enumeratesSpl xs (successFib A anchor)) :
    let N := xs.length
    let M := (sumsSh n s A).1
    let D := (sumsSh n s A).2
    let q := splitCountSh n s A
    M≤N+D ∧ N≤M ∧ (N=M ↔ q=0) ∧ (M=N+D ↔ q≤1) := by sorry
omit [NeZero n] in
theorem singleSh (A : Fin r → Nat) (hr : 0<r) (hs : s<n)
    (massA : sigma (List.finRange r) A=2*n+s) :
    let B := (List.finRange r).map A
    (partitions r B).filter (fun b => b.length == 1)=[[B]] ∧ res n B=s := by sorry
omit [NeZero n] in
theorem positiveSh (A : Fin r → Nat) (hr : 0<r) (hs : s<n)
    (massA : sigma (List.finRange r) A=2*n+s) :
    0<(sumsSh n s A).1 := by sorry
theorem relativeSh (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (massA : sigma (List.finRange r) A=2*n+s) (anchor : Fin r)
    (xs : List (Fin r → Fin n)) (dx : enumeratesSpl xs (successFib A anchor)) :
    let M := (sumsSh n s A).1
    0<M ∧ xs.length≤M ∧ 2*n*(M-xs.length) ≤ (r*(r-1)+2*(r-1)*s)*M := by sorry
theorem precisionSh (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (massA : sigma (List.finRange r) A=2*n+s) (anchor : Fin r)
    (xs : List (Fin r → Fin n)) (dx : enumeratesSpl xs (successFib A anchor))
    (k : Nat) (small : k*(r*(r+s))<n) :
    let M := (sumsSh n s A).1
    0<M ∧ xs.length≤M ∧ k*(M-xs.length)<M := by sorry
theorem uniformSh (R S : Nat → Nat)
    (small : ∀ k, ∃ n₀, ∀ n≥n₀, k*(R n*(R n+S n))<n) :
    ∀ k, ∃ n₀, ∀ n≥n₀, ∀ [NeZero n], ∀ (A : Fin (R n) → Nat) (anchor : Fin (R n)),
      S n<n → sigma (List.finRange (R n)) A=2*n+S n →
      ∀ xs : List (Fin (R n) → Fin n), enumeratesSpl xs (successFib A anchor) →
        let M := (sumsSh n (S n) A).1
        0<M ∧ xs.length≤M ∧ k*(M-xs.length)<M := by sorry
omit [NeZero n] in
theorem first_onlySh (l : Block) (ne : l ≠ []) (hs : s<n)
    (no : ((partitions l.length l).filter
      (fun bs => bs.length == 2 && sigma bs (res n) == s)).length=0)
    (bs : Blocks) (mem : bs∈partitions l.length l) (ok : sigma bs (res n)=s) :
    bs.length=1 := by sorry
omit [NeZero n] in
theorem filter_zeroSh {α : Type} (l : List α) (b : α → Bool) (f : α → Nat)
    (h : ∀ x∈l, b x=false → f x=0) :
    sigma l f=sigma (l.filter b) f := by sorry
theorem baselineSh (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (massA : sigma (List.finRange r) A=2*n+s) (anchor : Fin r)
    (xs : List (Fin r → Fin n)) (dx : enumeratesSpl xs (successFib A anchor))
    (no : splitCountSh n s A=0) :
    xs.length=factorial (r-1)*ordChoose (s+r-1) (r-1) := by sorry
end Circle
namespace Circle
theorem bounds_placements (n r s : Nat) [NeZero n] (hr : 0<r) (A : Fin r → Nat)
    (hs : s<n) (massA : sigma (List.finRange r) A=2*n+s) :
    let N := placements (((List.finRange r).map A).drop 1) (arc (0 : Fin n) (A ⟨0,hr⟩))
    let M := (sumsSh n s A).1
    let D := (sumsSh n s A).2
    let q := splitCountSh n s A
    0<M ∧ (M:Int)-D ≤ N ∧ N ≤ M ∧ (N=M ↔ q=0) ∧ (N=(M:Int)-D ↔ q≤1) ∧
      (q=0 → N=(↑(factorial (r-1)*ordChoose (s+r-1) (r-1)) : Int)) ∧
      2*n*((M:Int)-N) ≤ ↑((r*(r-1)+2*(r-1)*s)*M) := by sorry
end Circle
