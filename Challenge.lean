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
variable {V : Type} {n : Nat}
def rMark {ds : DShape} (x : DVert ds) := decide (2≤x.val.1.length)
def rDraw (ds : DShape) (ps : PairsPth) :=
  ∃ t h : Nat → DVert ds, dInc ds Prod.fst t ∧ dInc ds Prod.snd h ∧
    ∃ x, chainPth t h rMark x x ps
def rSimple (ds : DShape) (u : Block) :=
  ∃ t h : Nat → DVert ds, dInc ds Prod.fst t ∧ dInc ds Prod.snd h ∧ simplePth t h u
def rSmall (a c : Block) := ∃ i∈a, ∀ j∈c, i<j
def rSorted (b : Times) (n : Nat) (ps : PairsPth) :=
  ∃ a c rest, ps=(a,c)::rest ∧ wtPth b c=wtPth b a+n ∧ bluePth b rest ∧
    ∀ d∈rest, rSmall d.1 d.2
def rCode (b : Times) (n : Nat) (u : Block) (ps : PairsPth) :=
  u.Perm (bothPth ps) ∧ (∀ d∈ps, d.1≠[] ∧ d.2≠[]) ∧ rSorted b n ps
theorem rIncMem (ds : DShape) (u : Block) (sel : DVtx → Block)
    (p : u.Perm (ds.flatMap sel)) (t : Nat → DVert ds) (ht : dInc ds sel t)
    (i : Nat) (hi : i∈u) : i∈sel (t i).val := by sorry
theorem rIncAgree (ds : DShape) (u : Block) (sel : DVtx → Block)
    (p : u.Perm (ds.flatMap sel)) (t h : Nat → DVert ds)
    (ht : dInc ds sel t) (hh : dInc ds sel h)
    (i : Nat) (hi : i∈u) : h i=t i := by sorry
theorem rOutCount (ds : DShape) (u : Block) (hd : ds∈dShapes u.length u u)
    (du : u.Nodup) (t : Nat → DVert ds) (ht : dInc ds Prod.fst t)
    (v : DVert ds) : (u.map t).count v=v.val.1.length := by sorry
theorem rGraph (ds : DShape) (u : Block) (hd : ds∈dShapes u.length u u)
    (t h : Nat → DVert ds) (ht : dInc ds Prod.fst t) (hh : dInc ds Prod.snd h)
    (conn : dConn u ds) : balanced t h u ∧ joined t h u := by sorry
def rLength (b : Times) (n : Nat) (u : Block) : Times :=
  fun i => if i∈u then b i else n
theorem rLenEq (b : Times) (n : Nat) (u w : Block) (s : w⊆u) :
    wtPth (rLength b n u) w=wtPth b w := by sorry
theorem rLenNo (b : Times) (n : Nat) (u : Block) (no : noTriplePth b n u) :
    noTriplePth (rLength b n u) n u := by sorry
theorem rIncidence [NeZero n] (b : Times) (u : Block) (ds : DShape)
    (hd : ds∈dShapes u.length u u) (du : u.Nodup) (ne : u≠[])
    (conn : dConn u ds) (ok : dOK n b ds) :
    ∃ t h : Nat → DVert ds, ∃ f : DVert ds → Fin n,
      dInc ds Prod.fst t ∧ dInc ds Prod.snd h ∧
      balanced t h u ∧ joined t h u ∧
      respects t h (fun i => Fin.ofNat n (rLength b n u i)) f := by sorry
theorem rLenPos [NeZero n] (b : Times) (pos : ∀ i, 0<b i) (u : Block) :
    ∀ i, 0<rLength b n u i := by sorry
theorem rMarkEq (ds : DShape) (u : Block) (hd : ds∈dShapes u.length u u)
    (du : u.Nodup) (t : Nat → DVert ds) (ht : dInc ds Prod.fst t)
    (a c : Block) (p : u.Perm (a++c)) (da : (a.map t).Nodup) (dc : (c.map t).Nodup) :
    commonPth t a c=rMark ∧ ∀ v : DVert ds, v.val.1.length≤2 := by sorry
theorem rSimpleDegree (ds : DShape) (u : Block) (hd : ds∈dShapes u.length u u)
    (du : u.Nodup) (a : Block) (p : u.Perm a) (g : rSimple ds a)
    (v : DVert ds) : v.val.1.length≤1 := by sorry
theorem rSplit (t h : Nat → V) (p : V → Bool) (x y : V) (ps qs : PairsPth) :
    chainPth t h p y x (ps++qs) ↔
      ∃ z, chainPth t h p z x ps ∧ chainPth t h p y z qs := by sorry
theorem rBothAppend (ps qs : PairsPth) :
    bothPth (ps++qs)=bothPth ps++bothPth qs := by sorry
theorem rSmaller (a c : Block) (nd : (a++c).Nodup) (na : a≠[]) (nc : c≠[]) :
    rSmall a c ∨ rSmall c a := by sorry
theorem rSortBlue (b : Times) (t h : Nat → V) (p : V → Bool)
    (x y : V) (ps : PairsPth) (w : chainPth t h p y x ps)
    (d : (bothPth ps).Nodup) (g : bluePth b ps) :
    ∃ qs, (bothPth ps).Perm (bothPth qs) ∧ chainPth t h p y x qs ∧
      bluePth b qs ∧ ∀ a∈qs, rSmall a.1 a.2 := by sorry
theorem rSortCode (b : Times) (n : Nat) (u : Block) (du : u.Nodup)
    (ds : DShape) (ps : PairsPth) (p : u.Perm (bothPth ps))
    (red : redPth (rLength b n u) n ps) (draw : rDraw ds ps) :
    ∃ qs, rCode b n u qs ∧ rDraw ds qs := by sorry
theorem rAnchor (ds : DShape) (a : Nat) (u l : Block)
    (p : (a::u).Perm l) (g : rSimple ds l) :
    ∃ w, w.Perm u ∧ rSimple ds (a::w) := by sorry
theorem rClassify [NeZero n] (b : Times) (u : Block) (ds : DShape)
    (hd : ds∈dShapes u.length u u) (du : u.Nodup) (pos : ∀ i, 0<b i)
    (mass : wtPth b u=3*n) (no : noTriplePth b n u) (conn : dConn u ds) (ok : dOK n b ds) :
    (∀ v : DVert ds, v.val.1.length≤2) ∧
    ((∃ l, u.Perm l ∧ rSimple ds l) ∨ ∃ ps, rCode b n u ps ∧ rDraw ds ps) := by sorry
theorem rDegree [NeZero n] (b : Times) (u : Block) (ds : DShape)
    (hd : ds∈dShapes u.length u u) (du : u.Nodup) (pos : ∀ i, 0<b i)
    (mass : wtPth b u=3*n) (no : noTriplePth b n u) (conn : dConn u ds) (ok : dOK n b ds)
    (v : DVert ds) : v.val.1.length≤2 := by sorry
theorem rExtract [NeZero n] (b : Times) (a : Nat) (u : Block) (ds : DShape)
    (hd : ds∈dShapes (a::u).length (a::u) (a::u)) (du : (a::u).Nodup)
    (pos : ∀ i, 0<b i) (mass : wtPth b (a::u)=3*n) (no : noTriplePth b n (a::u))
    (conn : dConn (a::u) ds) (ok : dOK n b ds) :
    (∃ w, w.Perm u ∧ rSimple ds (a::w)) ∨ ∃ ps, rCode b n (a::u) ps ∧ rDraw ds ps := by sorry
theorem rExtractComplement [NeZero n] (b : Times) (a : Nat) (u l c : Block) (ds : DShape)
    (hd : ds∈dShapes (a::u).length (a::u) (a::u)) (du : (a::u).Nodup)
    (pos : ∀ i, 0<b i) (mass : wtPth b l=3*n) (no : noTriplePth b n l)
    (split : l.Perm (c++(a::u))) (wa : wtPth b c=n)
    (conn : dConn (a::u) ds) (ok : dOK n b ds) :
    ∃ w, w.Perm u ∧ rSimple ds (a::w) := by sorry
theorem rSimpleUnique (a : Nat) (u : Block) (ds : DShape)
    (hd : ds∈dShapes (a::u).length (a::u) (a::u))
    (w z : Block) (pw : w.Perm u) (pz : z.Perm u)
    (g : rSimple ds (a::w)) (k : rSimple ds (a::z)) : w=z := by sorry
theorem rExclusion (b : Times) (n : Nat) (u : Block) (ds : DShape)
    (hd : ds∈dShapes u.length u u) (du : u.Nodup) (w : Block) (p : u.Perm w)
    (g : rSimple ds w) (ps : PairsPth) (c : rCode b n u ps) (k : rDraw ds ps) : False := by sorry
theorem rMoveLeg {p : V → Bool} (t h t' h' : Nat → V) (a : Block)
    (x y : V) (r : legPth t h p x y a) (m : sameOnPth a t h t' h') :
    legPth t' h' p x y a := by sorry
theorem rMoveChain {p : V → Bool} (t h t' h' : Nat → V) (ps : PairsPth)
    (x y : V) (r : chainPth t h p y x ps) (m : sameOnPth (bothPth ps) t h t' h') :
    chainPth t' h' p y x ps := by sorry
theorem rUnmarked (ds : DShape) (u : Block) (hd : ds∈dShapes u.length u u)
    (t : Nat → DVert ds) (ht : dInc ds Prod.fst t)
    (i j : Nat) (hi : i∈u) (hj : j∈u) (eq : t i=t j) (m : rMark (t i)≠true) : i=j := by sorry
theorem rLegFirst (t h : Nat → V) (p : V → Bool) (x y : V) (a : Block)
    (r : legPth t h p x y a) :
    a.headD 0 ∈ a ∧ t (a.headD 0)=x := by sorry
theorem rLegMarked (t h : Nat → V) (p : V → Bool) (x y : V) (a : Block)
    (r : legPth t h p x y a) (i : Nat) (hi : i∈a) (m : p (t i)=true) :
    t i=x := by sorry
theorem rLegSame (ds : DShape) (u : Block) (hd : ds∈dShapes u.length u u)
    (t h : Nat → DVert ds) (ht : dInc ds Prod.fst t)
    (x y z : DVert ds) (a c : Block) (ha : a⊆u) (hc : c⊆u)
    (r : legPth t h rMark x y a) (s : legPth t h rMark x z c)
    (my : rMark y=true) (mz : rMark z=true) (e : a.headD 0=c.headD 0) :
    a=c ∧ y=z := by sorry
theorem rTwoHeads (l : Block) (lim : l.length≤2) (i j : Nat)
    (hi : i∈l) (hj : j∈l) (ne : i≠j) (k : Nat) (hk : k∈l) :
    k=i ∨ k=j := by sorry
theorem rFork (ds : DShape) (u : Block) (hd : ds∈dShapes u.length u u)
    (lim : ∀ v : DVert ds, v.val.1.length≤2)
    (t h : Nat → DVert ds) (ht : dInc ds Prod.fst t)
    (x y z : DVert ds) (a c g k : Block)
    (sa : (a++c)⊆u) (sg : (g++k)⊆u)
    (da : (a++c).Nodup) (dg : (g++k).Nodup)
    (r : legPth t h rMark x y a) (s : legPth t h rMark x y c)
    (w : legPth t h rMark x z g) (v : legPth t h rMark x z k)
    (my : rMark y=true) (mz : rMark z=true) :
    y=z ∧ ((a=g ∧ c=k) ∨ (a=k ∧ c=g)) := by sorry
theorem rStartMark (t h : Nat → V) (p : V → Bool) (x y : V) (ps : PairsPth)
    (w : chainPth t h p y x ps) (m : p y=true) : p x=true := by sorry
theorem rLocate (t h : Nat → V) (p : V → Bool) (x y : V) (ps : PairsPth)
    (w : chainPth t h p y x ps) (my : p y=true) (i : Nat)
    (hi : i∈bothPth ps) (m : p (t i)=true) :
    ∃ d∈ps, ∃ z, legPth t h p (t i) z d.1 ∧ legPth t h p (t i) z d.2 ∧ p z=true := by sorry
theorem rForkInside (ps : PairsPth) (u : Block) (du : u.Nodup) (p : u.Perm (bothPth ps))
    (d : PairPth) (hd : d∈ps) :
    (d.1++d.2)⊆u ∧ (d.1++d.2).Nodup := by sorry
theorem rSmallAsymm (a c : Block) (m : rSmall a c) (k : rSmall c a) : False := by sorry
theorem rBlueUnique (ds : DShape) (u : Block) (hd : ds∈dShapes u.length u u)
    (lim : ∀ v : DVert ds, v.val.1.length≤2) (t h : Nat → DVert ds)
    (ht : dInc ds Prod.fst t) (x y : DVert ds) (my : rMark y=true)
    (ps qs : PairsPth)
    (w : chainPth t h rMark y x ps) (v : chainPth t h rMark y x qs)
    (sp : bothPth ps⊆u) (sq : bothPth qs⊆u)
    (dp : (bothPth ps).Nodup) (dq : (bothPth qs).Nodup)
    (ap : ∀ d∈ps, rSmall d.1 d.2) (aq : ∀ d∈qs, rSmall d.1 d.2)
    (len : (bothPth ps).length=(bothPth qs).length) : ps=qs := by sorry
theorem rRedRoot [NeZero n] (b : Times) (ds : DShape) (u : Block)
    (hd : ds∈dShapes u.length u u) (du : u.Nodup)
    (lim : ∀ v : DVert ds, v.val.1.length≤2)
    (t h : Nat → DVert ds) (ht : dInc ds Prod.fst t)
    (x y : DVert ds) (a c g k : Block) (ps qs : PairsPth)
    (p : u.Perm (bothPth ((a,c)::ps))) (q : u.Perm (bothPth ((g,k)::qs)))
    (ra : wtPth b c=wtPth b a+n) (rg : wtPth b k=wtPth b g+n) (blue : bluePth b qs)
    (w : chainPth t h rMark x x ((a,c)::ps))
    (v : chainPth t h rMark y y ((g,k)::qs)) :
    a=g ∧ c=k ∧ x=y := by sorry
theorem rCodeUnique [NeZero n] (b : Times) (u : Block) (ds : DShape)
    (hd : ds∈dShapes u.length u u) (du : u.Nodup)
    (lim : ∀ v : DVert ds, v.val.1.length≤2)
    (ps qs : PairsPth) (cp : rCode b n u ps) (cq : rCode b n u qs)
    (p : rDraw ds ps) (q : rDraw ds qs) : ps=qs := by sorry
end Circle
namespace Circle
variable {V W : Type} {n : Nat} [NeZero n]
def drawFibres (t h : Nat → V) (u v : Block) (ds : DShape) :=
  ∀ w∈ds, ∃ z : V, (∀ i, i∈w.1 ↔ i∈u ∧ t i=z) ∧ (∀ i, i∈w.2 ↔ i∈v ∧ h i=z)
theorem drawPerm_filter (t h : Nat → V) (u v : Block) (p : (u.map t).Perm (v.map h))
    (q : V → Bool) :
    ((u.filter fun i => q (t i)).map t).Perm ((v.filter fun i => q (h i)).map h) := by sorry
theorem drawShape_exists (t h : Nat → V) (k : Nat) (u v : Block) (lk : u.length ≤ k)
    (p : (u.map t).Perm (v.map h)) :
    ∃ ds∈dShapes k u v, drawFibres t h u v ds := by sorry
theorem drawFibres_drop (t h : Nat → V) (u v : Block) (w : DVtx) (ds : DShape)
    (f : drawFibres t h u v (w::ds)) (r s : Block)
    (a : r.Perm (ds.flatMap Prod.fst)) (b : s.Perm (ds.flatMap Prod.snd))
    (ur : r⊆u) (vs : s⊆v) : drawFibres t h r s ds := by sorry
theorem drawShape_unique (t h : Nat → V) (k : Nat) (u v : Block)
    (du : u.Nodup) (dv : v.Nodup) (ds es : DShape)
    (hd : ds∈dShapes k u v) (he : es∈dShapes k u v)
    (fd : drawFibres t h u v ds) (fe : drawFibres t h u v es) : ds=es := by sorry
theorem drawInc_iff (u : Block) (ds : DShape) (hd : ds∈dShapes u.length u u)
    (t h : Nat → DVert ds) (ht : dInc ds Prod.fst t) (hh : dInc ds Prod.snd h)
    (v : DVert ds) :
    (∀ i, i∈v.val.1 ↔ i∈u ∧ t i=v) ∧ (∀ i, i∈v.val.2 ↔ i∈u ∧ h i=v) := by sorry
theorem drawInc_fibres (u : Block) (ds : DShape) (hd : ds∈dShapes u.length u u)
    (t h : Nat → DVert ds) (ht : dInc ds Prod.fst t) (hh : dInc ds Prod.snd h) :
    drawFibres t h u u ds := by sorry
theorem drawLift (u : Block) (ds : DShape) (hd : ds∈dShapes u.length u u)
    (du : u.Nodup) (ne : u≠[]) (t h : Nat → V) (cov : drawFibres t h u u ds) :
    ∃ f : V → DVert ds, dInc ds Prod.fst (f ∘ t) ∧ dInc ds Prod.snd (f ∘ h) ∧
      ∀ i∈u, ∀ j∈u, f (t i)=f (t j) → t i=t j := by sorry
theorem drawTrace_map (t h : Nat → V) (f : V → W) (x y : V) (v : Block)
    (tr : traceWalk t h x v y) : traceWalk (f ∘ t) (f ∘ h) (f x) v (f y) := by sorry
theorem drawTrace_const (t h : Nat → V) (x y : V) (v : Block)
    (tr : traceWalk t h x v y) (f : V → Bool) (a : ∀ i∈v, f (t i)=f (h i)) :
    ∀ i∈v, f (t i)=f x := by sorry
theorem drawGraph_conn (u : Block) (ds : DShape) (hd : ds∈dShapes u.length u u)
    (t h : Nat → DVert ds) (ht : dInc ds Prod.fst t) (hh : dInc ds Prod.snd h)
    (v : Block) (perm : u.Perm v) (x : DVert ds) (tr : traceWalk t h x v x) :
    dConn u ds := by sorry
theorem drawConstruct (b : Times) (u : Block) (du : u.Nodup) (v : Block)
    (perm : u.Perm v) (ne : v≠[]) (t h : Nat → SitePth n) (x : SitePth n)
    (tr : traceWalk t h x v x) (q : respects t h (fun i => Fin.ofNat n (b i)) Prod.fst) :
    ∃ ds∈dShapes u.length u u, dConn u ds ∧ dOK n b ds ∧
      ∃ f : SitePth n → DVert ds, dInc ds Prod.fst (f ∘ t) ∧ dInc ds Prod.snd (f ∘ h) ∧
        ∀ i∈u, ∀ j∈u, f (t i)=f (t j) → t i=t j := by sorry
theorem drawTrace_sync (t h : Nat → V) (r s : Nat → W) (f : V → W)
    (l : Block) (x y : V) (z w : W)
    (p : traceWalk t h x l y) (q : traceWalk r s z l w)
    (a : ∀ i∈l, f (t i)=r i) (e : f y=w) :
    f x=z ∧ ∀ i∈l, f (h i)=s i := by sorry
theorem drawAlign (u : Block) (ds es : DShape)
    (hd : ds∈dShapes u.length u u) (t : Nat → DVert ds) (r : Nat → DVert es)
    (ht : dInc ds Prod.fst t)
    (eq : ∀ i∈u, ∀ j∈u, t i=t j ↔ r i=r j) :
    ∃ f : DVert ds → DVert es, (∀ v w, f v=f w → v=w) ∧ ∀ i∈u, f (t i)=r i := by sorry
theorem drawSame (u v : Block) (du : u.Nodup) (perm : u.Perm v) (ne : v≠[])
    (ds es : DShape) (hd : ds∈dShapes u.length u u) (he : es∈dShapes u.length u u)
    (t h : Nat → DVert ds) (r s : Nat → DVert es)
    (ht : dInc ds Prod.fst t) (hh : dInc ds Prod.snd h)
    (hr : dInc es Prod.fst r) (hs : dInc es Prod.snd s)
    (eq : ∀ i∈u, ∀ j∈u, t i=t j ↔ r i=r j)
    (x : DVert ds) (y : DVert es) (p : traceWalk t h x v x) (q : traceWalk r s y v y) :
    ds=es := by sorry
theorem drawSimple_unique (u v : Block) (du : u.Nodup) (perm : u.Perm v)
    (ds es : DShape) (hd : ds∈dShapes u.length u u) (he : es∈dShapes u.length u u)
    (d : rSimple ds v) (e : rSimple es v) : ds=es := by sorry
theorem drawTails_nd (u : Block) (ds : DShape) (hd : ds∈dShapes u.length u u)
    (du : u.Nodup) (v : DVert ds) : v.val.1.Nodup := by sorry
theorem drawSimple_weight (u v : Block) (du : u.Nodup) (perm : u.Perm v)
    (ds : DShape) (hd : ds∈dShapes u.length u u) (d : rSimple ds v) : dProd ds=1 := by sorry
theorem drawSimple (b : Times) (u v : Block) (du : u.Nodup) (perm : u.Perm v)
    (ne : v≠[]) (zero : n ∣ (u.map b).sum) :
    ∃ ds∈dShapes u.length u u, dConn u ds ∧ dOK n b ds ∧ rSimple ds v ∧ dProd ds=1 := by sorry
def drawSingles (r : Block) : Blocks := r.map fun i => [i]
def drawParts : PairsPth → Blocks
  | [] => []
  | (a,c)::ps =>
      [a.headD 0,c.headD 0]::(drawSingles (a.tail++c.tail) ++ drawParts ps)
theorem drawSingles_flat (r : Block) : (drawSingles r).flatten=r := by sorry
theorem drawParts_perm (ps : PairsPth) (ne : ∀ d∈ps, d.1≠[] ∧ d.2≠[]) :
    (bothPth ps).Perm (drawParts ps).flatten := by sorry
theorem drawParts_ne (ps : PairsPth) : ∀ r∈drawParts ps, r≠[] := by sorry
theorem drawParts_weight (ps : PairsPth) :
    ((drawParts ps).map (fun r => dWeight r.length)).prod = (-1:Int)^ps.length := by sorry
theorem drawPart_sub (l : Blocks) (u : Block) (p : u.Perm l.flatten)
    (w : Block) (hw : w∈l) : w⊆u := by sorry
theorem drawPart_nd (l : Blocks) (u : Block) (p : u.Perm l.flatten)
    (du : u.Nodup) (w : Block) (hw : w∈l) : w.Nodup := by sorry
theorem drawPart_dis (l : Blocks) (u : Block) (p : u.Perm l.flatten)
    (du : u.Nodup) (w z : Block) (hw : w∈l) (hz : z∈l)
    (i : Nat) (a : i∈w) (b : i∈z) : w=z := by sorry
def drawPartition (u : Block) (l : Blocks) (t : Nat → V) :=
  ∀ w∈l, ∀ i∈w, ∀ j∈u, t j=t i ↔ j∈w
omit [NeZero n] in
theorem drawNamed (ps : PairsPth) (ne : ∀ d∈ps, d.1≠[] ∧ d.2≠[])
    (t h : Nat → SitePth n) (x y : SitePth n) (d : drawnPth t h y x ps) :
    ∀ w∈drawParts ps, ∃ z, dSame t w z ∧ z.2∈w := by sorry
omit [NeZero n] in
theorem drawNamed_partition (u : Block) (ps : PairsPth) (du : u.Nodup)
    (perm : u.Perm (bothPth ps)) (ne : ∀ d∈ps, d.1≠[] ∧ d.2≠[])
    (t h : Nat → SitePth n) (x y : SitePth n) (d : drawnPth t h y x ps) :
    drawPartition u (drawParts ps) t := by sorry
theorem drawPartition_map (u : Block) (l : Blocks) (t : Nat → V) (f : V → W)
    (p : u.Perm l.flatten) (a : drawPartition u l t)
    (inj : ∀ i∈u, ∀ j∈u, f (t i)=f (t j) → t i=t j) :
    drawPartition u l (f ∘ t) := by sorry
def drawSizes {ds : DShape} (l : Blocks) (t : Nat → DVert ds) :=
  ∀ w∈l, ∀ i∈w, (t i).val.1.length=w.length
theorem drawPartition_size (u : Block) (ds : DShape) (hd : ds∈dShapes u.length u u)
    (du : u.Nodup) (l : Blocks) (p : u.Perm l.flatten)
    (t h : Nat → DVert ds) (ht : dInc ds Prod.fst t) (hh : dInc ds Prod.snd h)
    (a : drawPartition u l t) : drawSizes l t := by sorry
theorem drawSize_partition (u : Block) (ds : DShape) (hd : ds∈dShapes u.length u u)
    (du : u.Nodup) (l : Blocks) (p : u.Perm l.flatten)
    (t : Nat → DVert ds) (ht : dInc ds Prod.fst t)
    (same : ∀ w∈l, ∀ i∈w, ∀ j∈w, t i=t j) (sizes : drawSizes l t) :
    drawPartition u l t := by sorry
theorem drawInterior {ds : DShape} (t : Nat → DVert ds) (a : Block) :
    marksPth t rMark a=[] ↔ ∀ i∈a, (t i).val.1.length<2 := by sorry
theorem drawChain_sizes (u : Block) (ds : DShape) (hd : ds∈dShapes u.length u u)
    (t h : Nat → DVert ds) (x y : DVert ds) (ps : PairsPth)
    (q : chainPth t h rMark y x ps) (lim : ∀ v : DVert ds, v.val.1.length ≤ 2) :
    drawSizes (drawParts ps) t ∧
      ∀ w∈drawParts ps, ∀ i∈w, ∀ j∈w, t i=t j := by sorry
theorem drawChain_partition (u : Block) (ps : PairsPth) (du : u.Nodup)
    (perm : u.Perm (bothPth ps)) (ds : DShape) (hd : ds∈dShapes u.length u u)
    (t h : Nat → DVert ds) (ht : dInc ds Prod.fst t) (x : DVert ds)
    (q : chainPth t h rMark x x ps) (lim : ∀ v : DVert ds, v.val.1.length≤2) :
    drawPartition u (drawParts ps) t := by sorry
omit [NeZero n] in
theorem drawChain_lift (ds : DShape) (ps : PairsPth) (ne : ∀ d∈ps, d.1≠[] ∧ d.2≠[])
    (t h : Nat → SitePth n) (x y : SitePth n) (d : drawnPth t h y x ps)
    (f : SitePth n → DVert ds) (sizes : drawSizes (drawParts ps) (f ∘ t)) :
    chainPth (f ∘ t) (f ∘ h) rMark (f y) (f x) ps := by sorry
theorem drawChain_tour (t h : Nat → V) (p : V → Bool) (x y : V)
    (ps : PairsPth) (q : chainPth t h p y x ps) :
    traceWalk t h x (leftPth ps) y ∧ traceWalk t h x (rightPth ps) y := by sorry
theorem drawPaired_unique (u : Block) (ps : PairsPth) (du : u.Nodup)
    (perm : u.Perm (bothPth ps)) (ds es : DShape)
    (hd : ds∈dShapes u.length u u) (he : es∈dShapes u.length u u)
    (d : rDraw ds ps) (e : rDraw es ps)
    (ld : ∀ v : DVert ds, v.val.1.length≤2) (le : ∀ v : DVert es, v.val.1.length≤2) : ds=es := by sorry
theorem drawSize_count (d : Nat → Nat) (l : Blocks)
    (ok : ∀ w∈l, ∀ i∈w, d i=w.length) (k : Nat) :
    (l.flatten.map d).count k = k * (l.map List.length).count k := by sorry
theorem drawSize_perm (d : Nat → Nat) (l r : Blocks) (p : l.flatten.Perm r.flatten)
    (kl : ∀ w∈l, w≠[]) (kr : ∀ w∈r, w≠[])
    (hl : ∀ w∈l, ∀ i∈w, d i=w.length) (hr : ∀ w∈r, ∀ i∈w, d i=w.length) :
    (l.map List.length).Perm (r.map List.length) := by sorry
theorem drawSizes_weight (u : Block) (ps : PairsPth) (perm : u.Perm (bothPth ps))
    (ne : ∀ d∈ps, d.1≠[] ∧ d.2≠[]) (ds : DShape) (hd : ds∈dShapes u.length u u)
    (t : Nat → DVert ds) (ht : dInc ds Prod.fst t) (sizes : drawSizes (drawParts ps) t) :
    dProd ds=(-1:Int)^ps.length := by sorry
theorem drawPaired_weight (u : Block) (ps : PairsPth) (perm : u.Perm (bothPth ps))
    (ds : DShape) (hd : ds∈dShapes u.length u u) (d : rDraw ds ps)
    (lim : ∀ v : DVert ds, v.val.1.length≤2) : dProd ds=(-1:Int)^ps.length := by sorry
theorem drawPaired_words (b : Times) (u : Block) (du : u.Nodup)
    (mass : wtPth b u=3*n) (a c : Block) (ps : PairsPth)
    (perm : u.Perm (bothPth ((a,c)::ps))) (ne : ∀ d∈(a,c)::ps, d.1≠[] ∧ d.2≠[])
    (red : wtPth b c=wtPth b a+n) (blue : bluePth b ps) :
    ∃ ds∈dShapes u.length u u, dConn u ds ∧ dOK n b ds ∧
      rDraw ds ((a,c)::ps) ∧ dProd ds=(-1:Int)^((a,c)::ps).length := by sorry
theorem drawPaired (b : Times) (u : Block) (du : u.Nodup)
    (mass : wtPth b u=3*n) (ps : PairsPth) (code : rCode b n u ps) :
    ∃ ds∈dShapes u.length u u, dConn u ds ∧ dOK n b ds ∧
      rDraw ds ps ∧ dProd ds=(-1:Int)^ps.length := by sorry
end Circle
