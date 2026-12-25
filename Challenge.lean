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
variable {n : Nat} {V : Type}
def familyFew (b : Times) (n : Nat) (l : Block) : Blocks :=
  ((cuts l).map Prod.fst).filter fun a => decide (wtPth b a=n)
def atomicFew (b : Times) (n : Nat) (l : Block) :=
  ∀ a c : Block, a.Nodup → c.Nodup → a ⊆ l → c ⊆ l →
    wtPth b a=n → wtPth b c=n → ∀ i, i∈a → i∈c → a.Perm c
def loopFew (t h : Nat → V) (a : Block) := ∃ x, traceWalk t h x a x
def meetsFew (t : Nat → V) (a c : Block) (x : V) := x∈a.map t ∧ x∈c.map t
def touchFew (t : Nat → V) (a c : Block) := ∃ x, meetsFew t a c x
def centralFew (t : Nat → V) (a c d : Block) :=
  (∃ x y, meetsFew t a c x ∧ meetsFew t a d y ∧ x≠y) ∧ ¬touchFew t c d
def shapesFew (t : Nat → V) (a c d : Block) :=
  (∃ x, x∈a.map t ∧ x∈c.map t ∧ x∈d.map t) ∨
  centralFew t a c d ∨ centralFew t c d a ∨ centralFew t d a c
def doubleLoopFew (t h : Nat → V) (b : Times) (n : Nat) (l : Block) :=
  ∃ a c, l.Perm (a++c) ∧ simplePth t h a ∧ simplePth t h c ∧
    wtPth b a=n ∧ ∃ x, meetsFew t a c x ∧ ∀ y, meetsFew t a c y → x=y
def tripleLoopFew (t h : Nat → V) (b : Times) (n : Nat) (l : Block) :=
  ∃ a c d, l.Perm (a++c++d) ∧ simplePth t h a ∧ simplePth t h c ∧ simplePth t h d ∧
    wtPth b a=n ∧ wtPth b c=n ∧ wtPth b d=n ∧ shapesFew t a c d
def splitsFew (l : Block) (F : Blocks) : PairsPth :=
  F.map fun a => (a,outsidePth l a)
def pairsFew : Blocks → PairsPth
  | [] => []
  | a::F => (F.map fun c => (a,c)) ++ pairsFew F
def legsFew (l : Block) (p : PairPth) : PairPth × PairsPth :=
  ((insidePth p.1 p.2,outsidePth l (p.1++p.2)),
   [(outsidePth p.1 p.2,outsidePth p.2 p.1)])
def crossingSumFew (l : Block) (F : Blocks) :=
  tot (pairsFew F) fun p =>
    (factorial (insidePth p.1 p.2).length : Int) * factorial (outsidePth p.1 p.2).length *
      factorial (outsidePth p.2 p.1).length * factorial (outsidePth l (p.1++p.2)).length
def pairedSumFew (n : Nat) (l : Block) (F : Blocks) :=
  (cycPth l.length:Int) + tot (splitsFew l F) (splitTermPth n) +
    tot (splitsFew l F) (fun p => signedWordsPth p []) +
    tot ((pairsFew F).map (legsFew l)) (fun p => signedWordsPth p.1 p.2)
def centralCodesFew (a c d : Block) :=
  (wordsPth [a,c,d]).flatMap fun w => (List.range (a.length-1)).map (w,·)
def commonSumFew (a c d : Block) := tot (wordsPth [a,c,d]) (fun _ => (4:Int))
def centralSumFew (a c d : Block) := tot (centralCodesFew a c d) (fun _ => (1:Int))
def allThreeFew (a c d : Block) := commonSumFew a c d +
  centralSumFew a c d + centralSumFew c d a + centralSumFew d a c
def cycleSumFew (l : Block) : Int := factorial (l.length-1)
def unionSumFew (a c : Block) := cycleSumFew (a++c) + signedWordsPth (a,c) []
def polynomialFew (n : Nat) (l a c d : Block) :=
  cycleSumFew l + signedWordsPth (a,c++d) [] + signedWordsPth (c,d++a) [] +
    signedWordsPth (d,a++c) [] + allThreeFew a c d +
    (n:Int) * (cycleSumFew a * unionSumFew c d + cycleSumFew c * unionSumFew d a +
      cycleSumFew d * unionSumFew a c) +
    (n:Int)^2 * cycleSumFew a * cycleSumFew c * cycleSumFew d
def extraFew (n m x y z : Nat) :=
  (factorial (x-1):Int) * factorial (y-1) * factorial (z-1) *
    ((n:Int)^2 - (n:Int)*((x:Int)*y + (y:Int)*z + (z:Int)*x) +
      ((m:Int)+1)*x*y*z)
def lengthsFew : Times
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 4
  | 4 => 6
  | _ => 7
def endsFew [NeZero n] (e : Fin n × Nat) := e.1 + Fin.ofNat n e.2
def pairFew (g f : Profile n) := S fun z => g z * f z
def primitiveFew (n : Nat) (l : Block) :=
  ∀ a c : Block, l.Perm (a++c) → a≠[] → c≠[] → ¬n ∣ a.sum
def atomFew (b : Times) (n : Nat) (l a : Block) :=
  n ∣ wtPth b a ∧ ∀ u : Block, u.Nodup → u ⊆ l → n ∣ wtPth b u →
    ∀ i∈a, i∈u → a ⊆ u
def combineFew (b : Times) (i j : Nat) : Times := fun x =>
  if x=i then b i+b j else b x
variable [NeZero n]
def labelFew (n : Nat) [NeZero n] (b : Times) (s : Block) :=
  s.map fun i => Fin.ofNat n (b i)
def difFew (n : Nat) [NeZero n] (b : Times) (i : Nat) := dif 0 (Fin.ofNat n (b i))
def anchorFew (n : Nat) [NeZero n] (b : Times) (i : Nat) (s : Block) :=
  Bal (labelFew n b s) (difFew n b i)
def freeFew (n : Nat) [NeZero n] (b : Times) (s : Block) :=
  Bal (labelFew n b s) (fun _ => 0)
def forkFew (n : Nat) [NeZero n] (b : Times) (i j : Nat) (s : Block) :=
  Bal (labelFew n b s) (stepD (difFew n b i) (Fin.ofNat n (b j)) 0)
def validFew (b : Times) (s : Block) (f : Profile n) (x : DStarts n) :=
  ∀ z, f z+dFlux b s x z=0
open scoped Classical in
noncomputable def flagFew (b : Times) (s : Block) (f : Profile n) (x : DStarts n) : Int :=
  if validFew b s f x then 1 else 0
def branchFew (n : Nat) [NeZero n] (b : Times) (i j : Nat) (s : Block) :=
  diffB (labelFew n b s) (difFew n b i) (Fin.ofNat n (b j))
def twoNumFew (n x y : Nat) : Int :=
  (cycPth (x+y):Int) + ((n:Int)-(x:Int)*y)*cycPth x*cycPth y
def threeNumFew (n x y z : Nat) : Int :=
  (cycPth (x+y+z):Int) +
  ((n:Int)-(x:Int)*(y+z))*cycPth x*cycPth (y+z) +
  ((n:Int)-(y:Int)*(z+x))*cycPth y*cycPth (z+x) +
  ((n:Int)-(z:Int)*(x+y))*cycPth z*cycPth (x+y) +
  extraFew n (x+y+z) x y z
def acrossFew (n x y z : Nat) : Int :=
  twoNumFew n (x+y) z - ((factorial x:Int)*twoNumFew n y z +
    (cycPth y:Int)*twoNumFew n (x+1) z -
    (factorial x:Int)*cycPth y*((n:Int)*cycPth z))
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
def rLength (b : Times) (n : Nat) (u : Block) : Times :=
  fun i => if i∈u then b i else n
end Circle
namespace Circle
variable {V W : Type} {n : Nat} [NeZero n]
def drawFibres (t h : Nat → V) (u v : Block) (ds : DShape) :=
  ∀ w∈ds, ∃ z : V, (∀ i, i∈w.1 ↔ i∈u ∧ t i=z) ∧ (∀ i, i∈w.2 ↔ i∈v ∧ h i=z)
def drawSingles (r : Block) : Blocks := r.map fun i => [i]
def drawParts : PairsPth → Blocks
  | [] => []
  | (a,c)::ps =>
      [a.headD 0,c.headD 0]::(drawSingles (a.tail++c.tail) ++ drawParts ps)
def drawPartition (u : Block) (l : Blocks) (t : Nat → V) :=
  ∀ w∈l, ∀ i∈w, ∀ j∈u, t j=t i ↔ j∈w
def drawSizes {ds : DShape} (l : Blocks) (t : Nat → DVert ds) :=
  ∀ w∈l, ∀ i∈w, (t i).val.1.length=w.length
end Circle
namespace Circle
abbrev PDatum := PairPth × PairsPth
def pNorm (d : PairPth) : PairPth := (d.1.mergeSort,d.2.mergeSort)
def pLe (d e : PairPth) := decide ([d.1,d.2] ≤ [e.1,e.2])
def pKey (d : PairPth) (ps : PairsPth) : PDatum :=
  (pNorm d,(ps.map pNorm).mergeSort pLe)
def pOrders : Nat → PairsPth → List PairsPth
  | 0, _ => [[]]
  | k+1, ps => ps.flatMap fun d => (pOrders k (ps.erase d)).map (d :: ·)
def pWords : PairsPth → List PairsPth
  | [] => [[]]
  | d::ps => (ordersPth d.1.length d.1).flatMap fun a =>
      (ordersPth d.2.length d.2).flatMap fun c => (pWords ps).map ((a,c) :: ·)
def pMass (ps : PairsPth) := weightPth (ps.flatMap fun d => [d.1,d.2])
def pExpand (d : PairPth) (ps : PairsPth) :=
  (pOrders ps.length ps).flatMap fun qs => pWords (d::qs)
def pReps {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a::l => if a∈l then pReps l else a::pReps l
def pLists {α : Type} (l : List α) : Nat → List (List α)
  | 0 => [[]]
  | k+1 => [] :: l.flatMap (fun i => (pLists l k).map (i::·))
def pCandidates (u : Block) : List PDatum :=
  let v := pLists u u.length
  let p := v.flatMap fun i => v.map (i,·)
  p.flatMap fun d => (pLists p u.length).map (d,·)
def pSplits (b : Times) (n : Nat) (u : Block) :=
  (cuts u).filter fun p => (p.1.map b).sum == n
open scoped Classical in
noncomputable def pHigher (b : Times) (n : Nat) (u : Block) :=
  pReps ((pCandidates u).filter fun p =>
    decide (p.2≠[] ∧ pKey p.1 p.2=p ∧ rCode b n u (p.1::p.2)))
def pSingleton (d : PairPth) : PDatum := (d,[])
noncomputable def pBuckets (b : Times) (n : Nat) (u : Block) :=
  (pSplits b n u).map pSingleton ++ pHigher b n u
noncomputable def pCodes (b : Times) (n : Nat) (u : Block) :=
  (pBuckets b n u).flatMap fun p => pExpand p.1 p.2
variable {n : Nat} [NeZero n]
abbrev PIndex := Sum Block PairsPth
def pSign : PIndex → Int
  | .inl _ => 1
  | .inr ps => (-1:Int)^ps.length
def pMatch (a : Nat) (ds : DShape) : PIndex → Prop
  | .inl w => rSimple ds (a::w)
  | .inr ps => rDraw ds ps
noncomputable def pIndices (b : Times) (n a : Nat) (u : Block) : List PIndex :=
  (ordersPth u.length u).map Sum.inl ++ (pCodes b n (a::u)).map Sum.inr
noncomputable def pLayer (b : Times) (n : Nat) (u : Block) (k : Nat) :=
  (pHigher b n u).filter (fun d => d.2.length+1 == k)
def pRange (m : Nat) := (List.range (m+1)).filter (fun k => decide (2≤k))
noncomputable def pOrderSum (b : Times) (n : Nat) (u : Block) :=
  tot (pRange u.length) fun k =>
    (-1:Int)^k * factorial (k-1) * tot (pLayer b n u k) (fun d => weightPth (blocksPth d.1 d.2))
def pPartition (b : Times) (n : Nat) (u : Block) (d : PairPth) (ps : PairsPth) :=
  u.Perm (bothPth (d::ps)) ∧ (∀ e∈d::ps, e.1≠[] ∧ e.2≠[]) ∧
    wtPth b d.2=wtPth b d.1+n ∧ bluePth b ps
open scoped Classical in
noncomputable def pOrient (d : PairPth) : PairPth :=
  if rSmall d.1 d.2 then d else (d.2,d.1)
noncomputable def pUnordered (d : PairPth) := pNorm (pOrient d)
end Circle
namespace Circle
variable {n : Nat}
def xCoefficient (d : PDatum) :=
  (-1:Int)^(d.2.length+1) * factorial d.2.length * weightPth (blocksPth d.1 d.2)
def xOrderTwo (d : PDatum) := decide (d.2.length=1)
noncomputable def xSecond (b : Times) (n : Nat) (l : Block) :=
  (pHigher b n l).filter xOrderTwo
open scoped Classical in
noncomputable def xOrient (u v : Block) : PairPth :=
  if rSmall u v then (u,v) else (v,u)
noncomputable def xKey (l : Block) (p : PairPth) :=
  pKey (insidePth p.1 p.2, outsidePth l (p.1++p.2))
    [xOrient (outsidePth p.1 p.2) (outsidePth p.2 p.1)]
theorem xNormOne (r s u v : Block) :
    pKey (r,s) [(u,v)] = (pNorm (r,s),[pNorm (u,v)]) := by sorry
theorem xOrientPos (u v : Block) (e : rSmall u v) : xOrient u v=(u,v) := by sorry
theorem xOrientNeg (u v : Block) (e : ¬rSmall u v) : xOrient u v=(v,u) := by sorry
theorem xOrientFlip (u v : Block) (d : (u++v).Nodup) (hu : u≠[]) (hv : v≠[]) :
    xOrient u v=xOrient v u := by sorry
theorem xPermSmall (a c u v : Block) (p : a.Perm u) (q : c.Perm v) (m : rSmall a c) :
    rSmall u v := by sorry
theorem xOrientPerm (a c u v : Block) (p : a.Perm u) (q : c.Perm v) :
    pNorm (xOrient a c)=pNorm (xOrient u v) := by sorry
theorem xOrientEq (a c u v : Block) (e : pNorm (xOrient a c)=pNorm (xOrient u v)) :
    (a.Perm u ∧ c.Perm v) ∨ (a.Perm v ∧ c.Perm u) := by sorry
theorem xPermInside (a c u v : Block) (p : a.Perm u) (q : c.Perm v) :
    (insidePth a c).Perm (insidePth u v) ∧ (outsidePth a c).Perm (outsidePth u v) := by sorry
theorem xPermKey (l a c u v : Block) (p : a.Perm u) (q : c.Perm v) :
    xKey l (a,c)=xKey l (u,v) := by sorry
theorem xNodupPair (F : Blocks) (df : F.Nodup) (a c : Block)
    (h : (a,c)∈pairsFew F) : a∈F ∧ c∈F ∧ a≠c ∧ (c,a)∉pairsFew F := by sorry
theorem xPairsNodup (F : Blocks) (df : F.Nodup) : (pairsFew F).Nodup := by sorry
theorem xPairsEither (F : Blocks) (a c : Block) (ha : a∈F) (hc : c∈F) (ne : a≠c) :
    (a,c)∈pairsFew F ∨ (c,a)∈pairsFew F := by sorry
theorem xFamilyPerm (b : Times) (n : Nat) (l a c : Block) (dl : l.Nodup)
    (ha : a∈familyFew b n l) (hc : c∈familyFew b n l) (p : a.Perm c) : a=c := by sorry
theorem xValid (b : Times) (n : Nat) (l : Block) (dl : l.Nodup)
    (pos : ∀ i, 0<b i) (mass : wtPth b l=3*n) (no : noTriplePth b n l)
    (a c : Block) (q : (a,c)∈pairsFew (familyFew b n l)) :
    validCrossPth b n l (insidePth a c) (outsidePth a c) (outsidePth c a)
      (outsidePth l (a++c)) := by sorry
theorem xBlueND (b : Times) (n : Nat) (l r u v s : Block) (dl : l.Nodup)
    (cross : validCrossPth b n l r u v s) : (u++v).Nodup := by sorry
theorem xValidCode (b : Times) (n : Nat) (l r u v s : Block)
    (cross : validCrossPth b n l r u v s) (m : rSmall u v) :
    rCode b n l [(r,s),(u,v)] := by sorry
theorem xCrossSwap (b : Times) (n : Nat) (l r u v s : Block)
    (cross : validCrossPth b n l r u v s) :
    validCrossPth b n l r v u s := by sorry
theorem xSecondKey (b : Times) (n : Nat) (l r u v s : Block) (dl : l.Nodup)
    (cross : validCrossPth b n l r u v s) :
    pKey (r,s) [xOrient u v] ∈ xSecond b n l := by sorry
theorem xInto (b : Times) (n : Nat) (l : Block) (dl : l.Nodup)
    (pos : ∀ i, 0<b i) (mass : wtPth b l=3*n) (no : noTriplePth b n l)
    (d : PairPth) (q : d∈pairsFew (familyFew b n l)) :
    xKey l d ∈ xSecond b n l := by sorry
theorem xKeyInject (b : Times) (n : Nat) (l : Block) (dl : l.Nodup) (d e : PairPth)
    (hd : d∈pairsFew (familyFew b n l)) (he : e∈pairsFew (familyFew b n l))
    (eq : xKey l d=xKey l e) : d=e := by sorry
theorem xFirst (b : Times) (n : Nat) (l : Block) :
    (pSplits b n l).map Prod.fst=familyFew b n l := by sorry
theorem xSplits (b : Times) (n : Nat) (l : Block) (dl : l.Nodup) :
    pSplits b n l=splitsFew l (familyFew b n l) := by sorry
theorem xReverse (b : Times) (n : Nat) (l a c : Block) (dl : l.Nodup)
    (da : a.Nodup) (dc : c.Nodup)
    (cross : validCrossPth b n l (insidePth a c) (outsidePth a c) (outsidePth c a)
      (outsidePth l (a++c))) : xKey l (a,c)=xKey l (c,a) := by sorry
theorem xCrossKey (b : Times) (n : Nat) (l r u v s : Block) (dl : l.Nodup)
    (mass : wtPth b l=3*n) (cross : validCrossPth b n l r u v s) (m : rSmall u v) :
    xKey l (r++u,r++v)=pKey (r,s) [(u,v)] := by sorry
theorem xExtract (b : Times) (n : Nat) (l r s u v : Block)
    (code : rCode b n l [(r,s),(u,v)]) :
    validCrossPth b n l r u v s ∧ rSmall u v := by sorry
theorem xOnto (b : Times) (n : Nat) (l : Block) (dl : l.Nodup)
    (pos : ∀ i, 0<b i) (mass : wtPth b l=3*n) (no : noTriplePth b n l)
    (d : PDatum) (hd : d∈xSecond b n l) :
    ∃ p∈pairsFew (familyFew b n l), xKey l p=d := by sorry
theorem xBijection (b : Times) (n : Nat) (l : Block) (dl : l.Nodup)
    (pos : ∀ i, 0<b i) (mass : wtPth b l=3*n) (no : noTriplePth b n l) :
    ((pairsFew (familyFew b n l)).map (xKey l)).Perm (xSecond b n l) := by sorry
theorem xFactor (r s u v : Block) :
    xCoefficient (pKey (r,s) [xOrient u v]) =
      (factorial r.length : Int) * factorial u.length * factorial v.length * factorial s.length := by sorry
theorem xTotPerm {α : Type} (l r : List α) (p : l.Perm r) (f : α → Int) :
    tot l f=tot r f := by sorry
theorem xSecondSum (b : Times) (n : Nat) (l : Block) (dl : l.Nodup)
    (pos : ∀ i, 0<b i) (mass : wtPth b l=3*n) (no : noTriplePth b n l) :
    tot (xSecond b n l) xCoefficient = crossingSumFew l (familyFew b n l) := by sorry
theorem xAtMostThree (b : Times) (n : Nat) (l : Block) (dl : l.Nodup)
    (mass : wtPth b l=3*n) (q : (familyFew b n l).length≤3) :
    xSecond b n l=pHigher b n l := by sorry
theorem xFewSum (b : Times) (n : Nat) (l : Block) (dl : l.Nodup)
    (pos : ∀ i, 0<b i) (mass : wtPth b l=3*n) (no : noTriplePth b n l)
    (q : (familyFew b n l).length≤3) :
    basicPth n l (pSplits b n l) + tot (pHigher b n l)
      (fun d => (-1:Int)^(d.2.length+1) * factorial d.2.length * weightPth (blocksPth d.1 d.2)) =
    basicPth n l (splitsFew l (familyFew b n l)) + crossingSumFew l (familyFew b n l) := by sorry
theorem xPlacements [NeZero n] (b : Times) (u : Block) (du : u.Nodup)
    (pos : ∀ i, 0<b i) (as : List Nat) (a : Nat) (mass : a+as.sum=2*n+1)
    (labels : u.map b=(a::as)++[n-1]) (no : noTriplePth b n u)
    (q : (familyFew b n u).length≤3) :
    placements as (arc (0 : Fin n) a) =
      basicPth n u (splitsFew u (familyFew b n u)) + crossingSumFew u (familyFew b n u) := by sorry
end Circle
namespace Circle
variable {n : Nat}
theorem sameMassFinish (b : Times) (pos : ∀ i, 0<b i) (a c : Block)
    (da : a.Nodup) (dc : c.Nodup) (inc : a ⊆ c) (wt : wtPth b a = wtPth b c) :
    a.Perm c := by sorry
theorem residualFinish (l a c u v : Block) (p : l.Perm (a++c))
    (q : l.Perm (u++v)) (e : u.Perm a) : v.Perm c := by sorry
theorem firstChoiceFinish (b : Times) (pos : ∀ i, 0<b i) (i : Nat) (s a c : Block)
    (d : (i::s).Nodup) (p : (i::s).Perm (a++c)) (ia : i∈a)
    (A : atomFew b n (i::s) a) (wa : wtPth b a=n) :
    ∃ r∈dFirst (i::s), r.1.Perm a ∧ r.2.Perm c ∧
      ∀ q∈dFirst (i::s), wtPth b q.1=n → q=r := by sorry
theorem pairOrderedFinish (b : Times) (pos : ∀ i, 0<b i) (i : Nat) (s a c : Block)
    (d : (i::s).Nodup) (p : (i::s).Perm (a++c)) (ia : i∈a)
    (A : atomFew b n (i::s) a) (wa : wtPth b a=n) (wc : wtPth b c=n) :
    dPairC n b (i::s)=dC a*dC c := by sorry
theorem pairValueFinish (b : Times) (pos : ∀ i, 0<b i) (l a c : Block)
    (d : l.Nodup) (p : l.Perm (a++c)) (A : atomFew b n l a) (C : atomFew b n l c)
    (wa : wtPth b a=n) (wc : wtPth b c=n) (hn : 0<n) :
    dPairC n b l=dC a*dC c := by sorry
variable [NeZero n]
theorem unionHFinish (b : Times) (pos : ∀ i, 0<b i) (l a c : Block)
    (d : l.Nodup) (p : l.Perm (a++c)) (A : atomFew b n l a) (C : atomFew b n l c)
    (wa : wtPth b a=n) (wc : wtPth b c=n) :
    dH n b l = (factorial (a.length+c.length-1):Int) -
      (factorial a.length:Int)*factorial c.length := by sorry
theorem quadOrderedFinish (b : Times) (pos : ∀ i, 0<b i) (i : Nat) (s a c r : Block)
    (d : (i::s).Nodup) (p : (i::s).Perm (a++(c++r))) (ia : i∈a)
    (A : atomFew b n (i::s) a) (C : atomFew b n (i::s) c) (R : atomFew b n (i::s) r)
    (wa : wtPth b a=n) (wc : wtPth b c=n) (wr : wtPth b r=n) :
    dQuad n b (i::s)=dC a*(dC c*dC r) := by sorry
theorem quadValueFinish (b : Times) (pos : ∀ i, 0<b i) (l a c r : Block)
    (d : l.Nodup) (p : l.Perm (a++c++r))
    (A : atomFew b n l a) (C : atomFew b n l c) (R : atomFew b n l r)
    (wa : wtPth b a=n) (wc : wtPth b c=n) (wr : wtPth b r=n) :
    dQuad n b l=dC a*(dC c*dC r) := by sorry
theorem linearTermFinish (b : Times) (pos : ∀ i, 0<b i) (l a c r x : Block)
    (d : l.Nodup) (p : l.Perm (a++c++r))
    (C : atomFew b n l c) (R : atomFew b n l r)
    (wc : wtPth b c=n) (wr : wtPth b r=n) (e : a.Perm x) :
    dC x * dH n b (outsidePth l x) = cycleSumFew a * unionSumFew c r := by sorry
theorem linearValueFinish (b : Times) (pos : ∀ i, 0<b i) (l a c r : Block)
    (d : l.Nodup) (few : (familyFew b n l).length ≤ 3) (p : l.Perm (a++c++r))
    (A : atomFew b n l a) (C : atomFew b n l c) (R : atomFew b n l r)
    (wa : wtPth b a=n) (wc : wtPth b c=n) (wr : wtPth b r=n) :
    dLinear n b l=cycleSumFew a * unionSumFew c r +
      cycleSumFew c * unionSumFew r a + cycleSumFew r * unionSumFew a c := by sorry
theorem constantValueFinish (b : Times) (pos : ∀ i, 0<b i) (l a c r : Block)
    (d : l.Nodup) (few : (familyFew b n l).length ≤ 3) (p : l.Perm (a++c++r))
    (A : atomFew b n l a) (C : atomFew b n l c) (R : atomFew b n l r)
    (wa : wtPth b a=n) (wc : wtPth b c=n) (wr : wtPth b r=n) :
    dH n b l = cycleSumFew l +
      signedWordsPth (a,c++r) [] + signedWordsPth (c,r++a) [] +
      signedWordsPth (r,a++c) [] + allThreeFew a c r := by sorry
theorem atomsFinish (b : Times) (pos : ∀ i, 0<b i) (l a c r : Block)
    (d : l.Nodup) (few : (familyFew b n l).length ≤ 3) (p : l.Perm (a++c++r))
    (wa : wtPth b a=n) (wc : wtPth b c=n) (wr : wtPth b r=n) :
    atomFew b n l a ∧ atomFew b n l c ∧ atomFew b n l r := by sorry
theorem twoPartsFinish (b : Times) (pos : ∀ i, 0<b i) (l a c r : Block)
    (d : l.Nodup) (few : (familyFew b n l).length ≤ 3) (p : l.Perm (a++c++r))
    (wa : wtPth b a=n) (wc : wtPth b c=n) (wr : wtPth b r=n) :
    dH n b (a++c) = (factorial (a.length+c.length-1):Int) -
      (factorial a.length:Int)*factorial c.length := by sorry
theorem coefficientsFinish (b : Times) (pos : ∀ i, 0<b i) (l a c r : Block)
    (d : l.Nodup) (few : (familyFew b n l).length ≤ 3) (p : l.Perm (a++c++r))
    (wa : wtPth b a=n) (wc : wtPth b c=n) (wr : wtPth b r=n) :
    dH n b l = dC l - (factorial a.length:Int)*factorial (c.length+r.length)
      - (factorial c.length:Int)*factorial (r.length+a.length)
      - (factorial r.length:Int)*factorial (a.length+c.length)
      + ((l.length:Int)+1)*factorial a.length*factorial c.length*factorial r.length ∧
    dLinear n b l = dC a * (dC (c++r) - (factorial c.length:Int)*factorial r.length) +
      dC c * (dC (r++a) - (factorial r.length:Int)*factorial a.length) +
      dC r * (dC (a++c) - (factorial a.length:Int)*factorial c.length) ∧
    dQuad n b l = dC a*(dC c*dC r) := by sorry
omit [NeZero n] in
theorem orderedTripleFinish (b : Times) (pos : ∀ i, 0<b i) (l a c r : Block)
    (d : l.Nodup) (mass : wtPth b l=3*n) (q : familyFew b n l=[a,c,r])
    (nd : (a++c++r).Nodup) :
    l.Perm (a++c++r) ∧ wtPth b a=n ∧ wtPth b c=n ∧ wtPth b r=n := by sorry
theorem tripleIffFinish (b : Times) (pos : ∀ i, 0<b i) (l a c r : Block)
    (d : l.Nodup) (mass : wtPth b l=3*n) (q : familyFew b n l=[a,c,r]) :
    ¬noTriplePth b n l ↔ (a++c++r).Nodup := by sorry
def valueFinish (n : Nat) (l : Block) (F : Blocks) : Int :=
  match F with
  | [] => factorial (l.length-1)
  | [a] => (factorial (l.length-1):Int) + ((n:Int)-(a.length:Int)*(↑(l.length-a.length) : Int)) *
      factorial (a.length-1) * factorial (l.length-a.length-1)
  | [a,c,r] => basicPth n l (splitsFew l F) +
      if (a++c++r).Nodup then extraFew n l.length a.length c.length r.length
      else crossingSumFew l F
  | _ => basicPth n l (splitsFew l F) + crossingSumFew l F
theorem placementsFinish (b : Times) (l : Block) (d : l.Nodup) (pos : ∀ i, 0<b i)
    (a : Nat) (as : Block) (m : a+as.sum=2*n+1) (labels : l.map b=(a::as)++[n-1])
    (few : (familyFew b n l).length≤3) :
    placements as (arc (0:Fin n) a)=valueFinish n l (familyFew b n l) := by sorry
theorem corollarySevenFinish (a : Nat) (as : Block) (hn : 1<n)
    (lengths : ∀ i∈a::as, 0<i ∧ i<n) (m : a+as.sum=2*n+1) :
    let lengths' := (a::as)++[n-1]
    let b := dLengths lengths'
    let l := List.range lengths'.length
    (familyFew b n l).length ≤ 3 →
      placements as (arc (0:Fin n) a)=valueFinish n l (familyFew b n l) := by sorry
end Circle
