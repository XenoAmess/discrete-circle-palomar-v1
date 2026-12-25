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
variable {V : Type} {n : Nat}
def wtPth (b : Nat → Nat) (l : Block) := (l.map b).sum
def noTriplePth (b : Nat → Nat) (n : Nat) (l : Block) :=
  ∀ u v w : Block, l.Perm (u++v++w) →
    wtPth b u = n → wtPth b v = n → wtPth b w = n → False
def beforePth (x y : V) (l : List V) :=
  ∃ u v w : List V, l = u ++ x :: (v ++ y :: w)
def marksPth (t : Nat → V) (p : V → Bool) (l : Block) := (l.map t).filter p
def commonPth [DecidableEq V] (t : Nat → V) (u v : Block) (x : V) :=
  decide (x ∈ u.map t ∧ x ∈ v.map t)
def freshPth (t : Nat → V) (p : V → Bool) (l : Block) :=
  l=[] ∨ ∃ i a, l=i::a ∧ p (t i)=true
def legPth (t h : Nat → V) (p : V → Bool) (x y : V) (a : Block) :=
  a ≠ [] ∧ traceWalk t h x a y ∧ p x=true ∧ marksPth t p a.tail=[]
abbrev PairPth := Block × Block
abbrev PairsPth := List PairPth
def chainPth (t h : Nat → V) (p : V → Bool) (y : V) :
    V → PairsPth → Prop
  | x, [] => x=y
  | x, (a,c)::ps => ∃ z, legPth t h p x z a ∧ legPth t h p x z c ∧ chainPth t h p y z ps
def leftPth (ps : PairsPth) := ps.flatMap Prod.fst
def rightPth (ps : PairsPth) := ps.flatMap Prod.snd
def bluePth (b : Nat → Nat) (ps : PairsPth) :=
  ∀ d ∈ ps, wtPth b d.1=wtPth b d.2
def redPth (b : Nat → Nat) (n : Nat) (ps : PairsPth) :=
  ∃ u d v, ps=u++d::v ∧ bluePth b (u++v) ∧ wtPth b d.2=wtPth b d.1+n
variable {α β : Type}
def ordersPth : Nat → Block → Blocks
  | 0, _ => [[]]
  | k+1, xs => xs.flatMap fun i => (ordersPth k (xs.erase i)).map (i :: ·)
def wordsPth : Blocks → List Blocks
  | [] => [[]]
  | a::xs => (ordersPth a.length a).flatMap fun v => (wordsPth xs).map (v :: ·)
def weightPth (xs : Blocks) := (xs.map fun v => factorial v.length).prod
def sameBlocksPth : Blocks → Blocks → Prop
  | [], [] => True
  | v::ys, a::xs => v.Perm a ∧ sameBlocksPth ys xs
  | _, _ => False
def blocksPth (r : PairPth) (ps : PairsPth) := (r::ps).flatMap fun d => [d.1,d.2]
def codesPth (r : PairPth) (ps : PairsPth) :=
  (ordersPth ps.length (List.range ps.length)).flatMap fun v =>
    (wordsPth (blocksPth r ps)).map (v :: ·)
def insidePth (l a : Block) := l.filter fun i => decide (i∈a)
def outsidePth (l a : Block) := l.filter fun i => !decide (i∈a)
def validCrossPth (b : Nat → Nat) (n : Nat) (l r u v s : Block) :=
  l.Perm (r++u++v++s) ∧ r≠[] ∧ u≠[] ∧ v≠[] ∧ s≠[] ∧
  wtPth b u=wtPth b v ∧ wtPth b s=wtPth b r+n
def bothPth : PairsPth → Block
  | [] => []
  | (u,v)::ps => u++(v++bothPth ps)
abbrev SitePth (n : Nat) := Fin n × Nat
def sameOnPth (l : Block) (t h u v : Nat → V) :=
  ∀ i∈l, u i=t i ∧ v i=h i
def drawnPth (t h : Nat → SitePth n) (y : SitePth n) : SitePth n → PairsPth → Prop
  | x, [] => x=y
  | x, (a,c)::ps => ∃ z, traceWalk t h x a z ∧ traceWalk t h x c z ∧
      (∀ i∈a, (t i).2=i) ∧ (∀ i∈c.tail, (t i).2=i) ∧ drawnPth t h y z ps
def basePth (ps : PairsPth) (y : SitePth n) (p : Fin n) : SitePth n :=
  match ps with
  | [] => (p,y.2)
  | (a,_)::_ => (p,a.headD 0)
def cycPth (a : Nat) := factorial (a-1)
def splitMainPth (n : Nat) (p : Nat × Nat) : Int :=
  (n:Int) * (cycPth p.1 * (cycPth p.2*p.2) : Nat)
def splitLossPth (p : Nat × Nat) : Int :=
  (cycPth p.1 * (cycPth p.2*p.2) * (p.1*p.2+p.1) : Nat)
def splitBasePth (n : Nat) (p : Nat × Nat) : Int :=
  (n:Int) * (cycPth p.1 * cycPth (p.2+1) : Nat) -
    (factorial p.1 * factorial (p.2+1) : Nat)
def simplePth (t h : Nat → V) (u : Block) :=
  u≠[] ∧ (u.map t).Nodup ∧ ∃ x, traceWalk t h x u x
def splitTermPth (n : Nat) (a : PairPth) : Int :=
  (n:Int) * cycPth a.1.length * cycPth a.2.length
def basicPth (n : Nat) (l : Block) (F : PairsPth) :=
  (cycPth l.length:Int) +
    tot F (fun a => splitTermPth n a - factorial a.1.length * (factorial a.2.length : Int))
def signedWordsPth (r : PairPth) (ps : PairsPth) :=
  tot (codesPth r ps) (fun _ => (-1:Int)^(ps.length+1))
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
abbrev DVtx := Block × Block
abbrev DShape := List DVtx
def dWeight : Nat → Int
  | 1 => 1
  | 2 => -1
  | 3 => 4
  | _ => 0
def dShapes : Nat → Block → Block → List DShape
  | _, [], h => if h = [] then [[]] else []
  | 0, _::_, _ => []
  | k+1, a::t, h => (cuts t).flatMap fun p => (cuts h).flatMap fun q =>
      if p.1.length+1 = q.1.length then
        (dShapes k p.2 q.2).map ((a::p.1,q.1) :: ·)
      else []
def dProd (ds : DShape) : Int := (ds.map fun v => dWeight v.1.length).prod
def dCount {α : Type} [DecidableEq α] (x : Nat → α) (u : Block) (z : α) :=
  (u.map x).count z
def dSame {α : Type} (x : Nat → α) (u : Block) (z : α) := ∀ i ∈ u, x i = z
def dLocal {α : Type} (x y : Nat → α) (ds : DShape) :=
  ∀ v ∈ ds, ∃ z, dSame x v.1 z ∧ dSame y v.2 z
open scoped Classical in
noncomputable def dTerm {α : Type} (x y : Nat → α) (ds : DShape) :=
  if dLocal x y ds then dProd ds else 0
variable {α : Type} [DecidableEq α]
def dBinSum : Nat → (Nat → Int) → Int
  | 0, f => f 0
  | k+1, f => dBinSum k (fun i => f (i+1)) + dBinSum k f
variable {n : Nat} [NeZero n]
abbrev DStarts (n : Nat) := Nat → Fin n
def dEnd (b : Times) (x : DStarts n) : DStarts n := fun i => x i + Fin.ofNat n (b i)
def dUpd (a : Nat) (p : Fin n) (x : DStarts n) : DStarts n :=
  fun i => if i=a then p else x i
def dFree (n : Nat) [NeZero n] : Block → (DStarts n → Int) → Int
  | [], f => f (fun _ => 0)
  | a::u, f => S fun p => dFree n u (fun x => f (dUpd a p x))
def dFlux (b : Times) (u : Block) (x : DStarts n) (z : Fin n) :=
  tot u (fun i => hit (x i) z - hit (dEnd b x i) z)
open scoped Classical in
noncomputable def dAssignments (n : Nat) [NeZero n] (b : Times) (u : Block) (ds : DShape) :=
  dFree n u (fun x => if dLocal x (dEnd b x) ds then 1 else 0)
def dMono {β : Type} (c : Nat → β) (ds : DShape) := dLocal c c ds
def dFlag (r : Block) (i : Nat) : Bool := decide (i ∈ r)
def dConn (r : Block) (ds : DShape) :=
  ∀ c : Nat → Bool, dMono c ds → ∀ i ∈ r, ∀ j ∈ r, c i = c j
open scoped Classical in
noncomputable def dRefine (b : Times) (u : Block) (x : DStarts n) (P : DShape → Prop) :=
  tot (dShapes u.length u u) fun ds => if P ds then dTerm x (dEnd b x) ds else 0
def dTests (r : Block) :=
  (cuts r).filter fun p => p.1 != [] && p.2 != []
def dNone (l : List (Block × Block)) (ds : DShape) :=
  ∀ p ∈ l, ¬dMono (dFlag p.1) ds
def dDepends (u : Block) (f : DStarts n → Int) :=
  ∀ x y, (∀ i ∈ u, x i=y i) → f x=f y
noncomputable def dAll (n : Nat) [NeZero n] (b : Times) (u : Block) :=
  dFree n u (fun x => dRefine b u x (fun _ => True))
noncomputable def dJoined (n : Nat) [NeZero n] (b : Times) (u : Block) :=
  dFree n u (fun x => dRefine b u x (dConn u))
def dOK (n : Nat) [NeZero n] (b : Times) (ds : DShape) :=
  ∃ x : DStarts n, dLocal x (dEnd b x) ds
open scoped Classical in
noncomputable def dH (n : Nat) [NeZero n] (b : Times) (u : Block) :=
  tot (dShapes u.length u u) fun ds =>
    if dConn u ds ∧ dOK n b ds then dProd ds else 0
def dRemove : Block → (Nat → Block → Int) → Int
  | [], _ => 0
  | a::u, f => f a u + dRemove u (fun b s => f b (a::s))
def dC (u : Block) : Int := factorial (u.length-1)
def dFirst : Block → List (Block × Block)
  | [] => []
  | a::u => (cuts u).map fun p => (a::p.1,p.2)
def dPairs (n : Nat) (b : Times) (u : Block) :=
  (dFirst u).filter fun p => (p.1.map b).sum == n && (p.2.map b).sum == n
def dPairC (n : Nat) (b : Times) (u : Block) :=
  tot (dPairs n b u) fun p => dC p.1 * dC p.2
def dTriples (n : Nat) (b : Times) (u : Block) : List (Block × Block × Block) :=
  (dFirst u).flatMap fun p => if (p.1.map b).sum=n then
    (dPairs n b p.2).map (fun q => (p.1,q)) else []
def dQuad (n : Nat) (b : Times) (u : Block) :=
  tot (dTriples n b u) fun p => dC p.1 * (dC p.2.1 * dC p.2.2)
noncomputable def dLinear (n : Nat) [NeZero n] (b : Times) (u : Block) :=
  tot (dFirst u) fun p =>
    if (p.1.map b).sum=n then dC p.1*dH n b p.2 else
    if (p.2.map b).sum=n then dC p.2*dH n b p.1 else 0
abbrev DVert (ds : DShape) := {v // v∈ds}
abbrev DEdge (u : Block) := {i // i∈u}
def dInc (ds : DShape) (sel : DVtx → Block) (f : Nat → DVert ds) :=
  ∀ v : DVert ds, ∀ i ∈ sel v.val, f i=v
def dEdgeMap {ds : DShape} (u : Block) (f : Nat → DVert ds) :=
  fun e : DEdge u => f e.val
def dGains (n : Nat) [NeZero n] (b : Times) (u : Block) :=
  fun e : DEdge u => Fin.ofNat n (b e.val)
def dFamily (n m : Nat) (b c : Times) (u : Block) :=
  ∀ r s, u.Perm (r++s) → ((r.map b).sum=n ↔ (r.map c).sum=m)
variable {m : Nat} [NeZero m]
def dLengths (l : Block) : Times := fun i => l[i]?.getD 1
end Circle
namespace Circle
def remEnl (n : Nat) (b : Times) (u : Block) := (u.map b).sum % n
def partsEnl (n : Nat) (b : Times) (xs : Block) (s : Nat) :=
  (partitions xs.length xs).filter fun bs => sigma bs (remEnl n b) == s
def markEnl (n : Nat) (b : Times) (z : Nat) (u : Block) :=
  if remEnl n b u = 1 then u ++ [z] else u
def joinEnl (n : Nat) (b : Times) (z : Nat) (bs : Blocks) :=
  bs.map (markEnl n b z)
theorem cutsEnl (xs : Block) (z : Nat) (p : Block × Block) :
    p ∈ cuts (xs++[z]) ↔ ∃ q ∈ cuts xs,
      p=(q.1++[z],q.2) ∨ p=(q.1,q.2++[z]) := by sorry
theorem residueEnl (n : Nat) (b : Times) (z : Nat) (hn : 1<n) (hz : b z=n-1) (u : Block) :
    remEnl n b (u++[z]) = 0 ↔ remEnl n b u = 1 := by sorry
theorem join_zeroEnl (n : Nat) (b : Times) (z : Nat) (bs : Blocks)
    (h : sigma bs (remEnl n b) = 0) : joinEnl n b z bs = bs := by sorry
theorem extendEnl (n : Nat) (b : Times) (z : Nat) (hn : 1<n) (hz : b z=n-1)
    (k : Nat) (xs : Block) (bs : Blocks) (m : bs ∈ partitions k xs)
    (h : sigma bs (remEnl n b) = 1) :
    joinEnl n b z bs ∈ partitions k (xs++[z]) ∧
    sigma (joinEnl n b z bs) (remEnl n b) = 0 := by sorry
theorem contractEnl (n : Nat) (b : Times) (z : Nat) (hn : 1<n) (hz : b z=n-1)
    (k : Nat) (xs : Block) (bs : Blocks) (m : bs ∈ partitions k (xs++[z]))
    (h : sigma bs (remEnl n b) = 0) :
    ∃ cs ∈ partitions k xs, sigma cs (remEnl n b) = 1 ∧ joinEnl n b z cs = bs := by sorry
theorem stripEnl (n : Nat) (b : Times) (z : Nat) (xs : Block) (hz : z ∉ xs)
    (s : Nat) (bs : Blocks) (m : bs ∈ partsEnl n b xs s) :
    (joinEnl n b z bs).map (fun u => u.erase z) = bs := by sorry
theorem bijectionEnl (n : Nat) (b : Times) (z : Nat) (xs : Block)
    (hn : 1<n) (hz : b z=n-1) (nd : (xs++[z]).Nodup) :
    ((partsEnl n b xs 1).map (joinEnl n b z)).Perm (partsEnl n b (xs++[z]) 0) := by sorry
theorem divisibleEnl (n : Nat) (b : Times) (bs : Blocks) :
    sigma bs (remEnl n b) = 0 ↔ ∀ u ∈ bs, n ∣ (u.map b).sum := by sorry
theorem uniqueEnl (n : Nat) (b : Times) (bs : Blocks)
    (h : sigma bs (remEnl n b) = 1) :
    ∃ us v ws, bs = us ++ v::ws ∧ remEnl n b v = 1 ∧
      (∀ u ∈ us, n ∣ (u.map b).sum) ∧ (∀ w ∈ ws, n ∣ (w.map b).sum) := by sorry
def groupEnl (n : Nat) (b : Times) (xs : Block) (s k : Nat) :=
  (partsEnl n b xs s).filter fun bs => bs.length == k
theorem group_sizeEnl (n : Nat) (b : Times) (z : Nat) (xs : Block) (k : Nat)
    (hn : 1<n) (hz : b z=n-1) (nd : (xs++[z]).Nodup) :
    (groupEnl n b xs 1 k).length = (groupEnl n b (xs++[z]) 0 k).length := by sorry
theorem original_countEnl (n : Nat) (b : Times) (xs : Block) (s k : Nat) :
    ((partitions (xs.map b).length (xs.map b)).filter
      (fun bs => bs.length == k && sigma bs (res n) == s)).length =
      (groupEnl n b xs s k).length := by sorry
def familyEnl (n : Nat) (b : Times) (xs : Block) :=
  (cuts xs).filter fun p => (p.1.map b).sum == n
def rootedEnl (n : Nat) (b : Times) (xs : Block) :=
  (dFirst xs).filter fun p =>
    !p.2.isEmpty && (remEnl n b p.1 + remEnl n b p.2 == 0)
def orderEnl (n : Nat) (b : Times) (p : Block × Block) :=
  if (p.1.map b).sum = n then p else (p.2,p.1)
theorem pairsEnl (n : Nat) (b : Times) (xs : Block) :
    groupEnl n b xs 0 2 = (rootedEnl n b xs).map (fun p => [p.1,p.2]) := by sorry
theorem flipEnl (xs : Block) (u v : Block) (h : (u,v) ∈ cuts xs) : (v,u) ∈ cuts xs := by sorry
theorem firstEnl (xs : Block) (ne : xs ≠ []) (p : Block × Block) :
    p ∈ cuts xs ↔ p ∈ dFirst xs ∨ (p.2,p.1) ∈ dFirst xs := by sorry
theorem mass_choiceEnl (n a c : Nat) (hn : 0<n) (p : 0<a) (q : 0<c) (m : a+c=3*n) :
    a%n + c%n = 0 ↔ (a=n ∧ c=2*n) ∨ (a=2*n ∧ c=n) := by sorry
theorem choiceEnl (n : Nat) (b : Times) (xs : Block) (hn : 0<n)
    (pos : ∀ i, 0<b i) (m : (xs.map b).sum=3*n) (p : Block × Block) :
    p ∈ rootedEnl n b xs ↔ p ∈ dFirst xs ∧
      (((p.1.map b).sum=n ∧ (p.2.map b).sum=2*n) ∨
       ((p.1.map b).sum=2*n ∧ (p.2.map b).sum=n)) := by sorry
theorem orientEnl (n : Nat) (b : Times) (xs : Block) (hn : 0<n)
    (pos : ∀ i, 0<b i) (m : (xs.map b).sum=3*n) (nd : xs.Nodup) :
    ((rootedEnl n b xs).map (orderEnl n b)).Perm (familyEnl n b xs) := by sorry
theorem split_countEnl (n : Nat) (b : Times) (xs : Block) (z : Nat) (hn : 1<n)
    (pos : ∀ i, 0<b i) (m : (xs.map b).sum=2*n+1) (hz : b z=n-1) (nd : (xs++[z]).Nodup) :
    ((partitions (xs.map b).length (xs.map b)).filter
      (fun bs => bs.length == 2 && sigma bs (res n) == 1)).length =
      (familyEnl n b (xs++[z])).length := by sorry
theorem mass_floorEnl (n : Nat) (b : Times) (bs : Blocks) (pos : ∀ i, 0<b i)
    (h : ∀ u ∈ bs, u ≠ []) (d : ∀ u ∈ bs, n ∣ (u.map b).sum) :
    bs.length*n ≤ (bs.flatten.map b).sum ∧
    (bs.length*n = (bs.flatten.map b).sum ↔ ∀ u ∈ bs, (u.map b).sum=n) := by sorry
theorem boundEnl (n : Nat) (b : Times) (xs : Block) (hn : 0<n) (pos : ∀ i, 0<b i)
    (m : (xs.map b).sum=3*n) (bs : Blocks) (h : bs ∈ partsEnl n b xs 0) :
    1 ≤ bs.length ∧ bs.length ≤ 3 ∧
    (bs.length=3 ↔ ∀ u ∈ bs, (u.map b).sum=n) := by sorry
theorem raw_threeEnl (k : Nat) (xs : Block) :
    (partitions (k+3) xs).filter (fun bs => bs.length == 3) =
      (dFirst xs).flatMap fun p =>
        ((dFirst p.2).filter fun q => !q.2.isEmpty).map (fun q => [p.1,q.1,q.2]) := by sorry
theorem triplesEnl (n : Nat) (b : Times) (xs : Block) (hn : 0<n) (pos : ∀ i, 0<b i)
    (m : (xs.map b).sum=3*n) :
    groupEnl n b xs 0 3 = (dTriples n b xs).map (fun p => [p.1,p.2.1,p.2.2]) := by sorry
theorem triple_countEnl (n : Nat) (b : Times) (xs : Block) (z : Nat) (hn : 1<n)
    (pos : ∀ i, 0<b i) (m : (xs.map b).sum=2*n+1) (hz : b z=n-1) (nd : (xs++[z]).Nodup) :
    ((partitions (xs.map b).length (xs.map b)).filter
      (fun bs => bs.length == 3 && sigma bs (res n) == 1)).length =
      (dTriples n b (xs++[z])).length := by sorry
def pairEnl (n : Nat) (p : Block × Block) : Nat × Nat :=
  (n * (cycPth p.1.length * cycPth p.2.length),
    factorial p.1.length * factorial p.2.length)
def valueEnl (n : Nat) : Blocks → Nat × Nat
  | [u] => (cycPth u.length,0)
  | [u,v] => pairEnl n (u,v)
  | _ => (0,0)
def realEnl (n : Nat) (b : Times) (bs : Blocks) :=
  unscaled n (ordWeight n) 1 (bs.map (List.map b))
theorem zero_weightEnl (n : Nat) (b : Times) (u : Block) (e : remEnl n b u=0) :
    ordWeight n (u.map b) = cycPth u.length := by sorry
theorem unit_weightEnl (n : Nat) (b : Times) (u : Block) (e : remEnl n b u=1) (ne : u≠[]) :
    ordWeight n (u.map b) = cycPth u.length * u.length := by sorry
theorem one_valueEnl (n : Nat) (b : Times) (z : Nat) (u : Block)
    (e : remEnl n b u=1) (ne : u≠[]) :
    realEnl n b [u] = valueEnl n (joinEnl n b z [u]) := by sorry
theorem pair_valueEnl (n : Nat) (b : Times) (z : Nat) (u v : Block)
    (hu : u ≠ []) (hv : v ≠ []) (a : remEnl n b u=0) (c : remEnl n b v=1) :
    realEnl n b [u,v] = valueEnl n (joinEnl n b z [u,v]) := by sorry
theorem pair_flipEnl (n : Nat) (p : Block × Block) :
    pairEnl n (p.2,p.1) = pairEnl n p := by sorry
theorem real_flipEnl (n : Nat) (b : Times) (u v : Block) :
    realEnl n b [u,v] = realEnl n b [v,u] := by sorry
theorem marked_valueEnl (n : Nat) (b : Times) (z : Nat) (xs : Block) (bs : Blocks)
    (h : bs ∈ partsEnl n b xs 1) (le : bs.length ≤ 2) :
    realEnl n b bs = valueEnl n (joinEnl n b z bs) := by sorry
theorem sum_permEnl {α : Type} (l k : List α) (f : α → Nat × Nat) (p : l.Perm k) :
    sumPairs l f = sumPairs k f := by sorry
theorem sum_filterEnl (n : Nat) (b : Times) (xs : Block) :
    sumPairs (partitions (xs.map b).length (xs.map b)) (unscaled n (ordWeight n) 1) =
      sumPairs (partsEnl n b xs 1) (realEnl n b) := by sorry
theorem smallEnl (n : Nat) (b : Times) (xs : Block) (hn : 0<n)
    (pos : ∀ i, 0<b i) (m : (xs.map b).sum=3*n) (t : dTriples n b xs=[])
    (bs : Blocks) (p : bs ∈ partsEnl n b xs 0) : bs.length ≤ 2 := by sorry
theorem exchange_sumEnl (n : Nat) (b : Times) (xs : Block) (z : Nat)
    (hn : 1<n) (pos : ∀ i, 0<b i) (m : (xs.map b).sum=2*n+1)
    (hz : b z=n-1) (nd : (xs++[z]).Nodup) (t : dTriples n b (xs++[z])=[]) :
    sumPairs (partitions (xs.map b).length (xs.map b)) (unscaled n (ordWeight n) 1) =
      sumPairs (partsEnl n b (xs++[z]) 0) (valueEnl n) := by sorry
theorem single_groupEnl (n : Nat) (b : Times) (xs : Block) (ne : xs≠[])
    (m : (xs.map b).sum=3*n) : groupEnl n b xs 0 1 = [[xs]] := by sorry
theorem sum_groupsEnl (n : Nat) (l : List Blocks) :
    sumPairs l (valueEnl n) =
      plusPair (sumPairs (l.filter (fun bs => bs.length == 1)) (valueEnl n))
               (sumPairs (l.filter (fun bs => bs.length == 2)) (valueEnl n)) := by sorry
theorem pair_orderEnl (n : Nat) (b : Times) (p : Block × Block) :
    pairEnl n (orderEnl n b p) = pairEnl n p := by sorry
theorem read_sumEnl (n : Nat) (b : Times) (xs : Block) (hn : 0<n)
    (pos : ∀ i, 0<b i) (m : (xs.map b).sum=3*n) (nd : xs.Nodup) :
    sumPairs (partsEnl n b xs 0) (valueEnl n) =
      plusPair (cycPth xs.length,0) (sumPairs (familyEnl n b xs) (pairEnl n)) := by sorry
theorem totalsEnl (n : Nat) (b : Times) (xs : Block) (z : Nat)
    (hn : 1<n) (pos : ∀ i, 0<b i) (m : (xs.map b).sum=2*n+1)
    (hz : b z=n-1) (nd : (xs++[z]).Nodup) (t : dTriples n b (xs++[z])=[]) :
    sumPairs (partitions (xs.map b).length (xs.map b)) (unscaled n (ordWeight n) 1) =
      plusPair (cycPth (xs++[z]).length,0)
        (sumPairs (familyEnl n b (xs++[z])) (pairEnl n)) := by sorry
theorem formulaEnl (n : Nat) (xs : Block) (F : PairsPth) :
    let x := plusPair (cycPth xs.length,0) (sumPairs F (pairEnl n))
    basicPth n xs F = (x.1:Int) - x.2 := by sorry
theorem baseEnl (n : Nat) (b : Times) (xs : Block) (z : Nat)
    (hn : 1<n) (pos : ∀ i, 0<b i) (m : (xs.map b).sum=2*n+1)
    (hz : b z=n-1) (nd : (xs++[z]).Nodup) (t : dTriples n b (xs++[z])=[]) :
    let counts := sumPairs (partitions (xs.map b).length (xs.map b)) (unscaled n (ordWeight n) 1)
    basicPth n (xs++[z]) (familyEnl n b (xs++[z])) = (counts.1:Int) - counts.2 := by sorry
theorem family_labelsEnl (n : Nat) (b : Times) (xs : Block) :
    (familyEnl n b xs).map Prod.fst =
      ((cuts xs).map Prod.fst).filter (fun u => decide (wtPth b u = n)) := by sorry
theorem family_uniqueEnl (n : Nat) (b : Times) (xs : Block) (nd : xs.Nodup) :
    ((familyEnl n b xs).map Prod.fst).Nodup := by sorry
theorem family_memEnl (n : Nat) (b : Times) (xs u : Block)
    (h : u ∈ (familyEnl n b xs).map Prod.fst) (nd : xs.Nodup) :
    u.Nodup ∧ u ⊆ xs ∧ wtPth b u=n := by sorry
theorem disjointEnl (n : Nat) (b : Times) (xs : Block) (nd : xs.Nodup)
    (m : wtPth b xs=3*n) (u v : Block)
    (hu : u ∈ (familyEnl n b xs).map Prod.fst)
    (hv : v ∈ (familyEnl n b xs).map Prod.fst)
    (d : ∀ i ∈ u, i ∉ v) :
    let w := outsidePth xs (u++v)
    w ∈ (familyEnl n b xs).map Prod.fst ∧ xs.Perm (u++v++w) := by sorry
theorem intersectEnl (n : Nat) (b : Times) (xs : Block) (nd : xs.Nodup)
    (m : wtPth b xs=3*n) :
    noTriplePth b n xs ↔
      ∀ u ∈ (familyEnl n b xs).map Prod.fst, ∀ v ∈ (familyEnl n b xs).map Prod.fst,
        ∃ i ∈ u, i ∈ v := by sorry
theorem linearEnl (n : Nat) [NeZero n] (b : Times) (xs : Block) (m : wtPth b xs=3*n) :
    dLinear n b xs = tot (familyEnl n b xs) (fun p => dC p.1 * dH n b p.2) := by sorry
theorem inputEnl (n : Nat) (xs : Block) (hn : 1<n) (lengths : ∀ a ∈ xs, 0<a ∧ a<n)
    (mass : xs.sum=2*n+1) :
    let l := xs++[n-1]
    let b := dLengths l
    let u := List.range l.length
    let F := familyEnl n b u
    let T := dTriples n b u
    let feasible (k : Nat) := (partitions xs.length xs).filter
      (fun bs => bs.length == k && sigma bs (res n) == 1)
    let counts := sumPairs (partitions xs.length xs) (unscaled n (ordWeight n) 1)
    (feasible 2).length = F.length ∧ (feasible 3).length = T.length ∧
    (noTriplePth b n u ↔ ∀ a ∈ F.map Prod.fst, ∀ c ∈ F.map Prod.fst, ∃ i ∈ a, i ∈ c) ∧
    (T = [] → basicPth n u F = (counts.1 : Int) - counts.2) := by sorry
end Circle
