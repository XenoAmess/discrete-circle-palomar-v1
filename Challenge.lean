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
variable {V : Type} {n : Nat}
def wtPth (b : Nat → Nat) (l : Block) := (l.map b).sum
theorem appendPth (b : Nat → Nat) (u v : Block) :
    wtPth b (u++v) = wtPth b u + wtPth b v := by sorry
theorem positivePth (b : Nat → Nat) (pos : ∀ i, 0 < b i) (l : Block) (ne : l ≠ []) :
    0 < wtPth b l := by sorry
def noTriplePth (b : Nat → Nat) (n : Nat) (l : Block) :=
  ∀ u v w : Block, l.Perm (u++v++w) →
    wtPth b u = n → wtPth b v = n → wtPth b w = n → False
theorem pathGainPth [NeZero n] (t h : Nat → V) (b : Nat → Nat) (f : V → Fin n)
    (q : respects t h (fun i => Fin.ofNat n (b i)) f)
    (x y : V) (l : Block) (w : traceWalk t h x l y) :
    f y = f x + Fin.ofNat n (wtPth b l) := by sorry
theorem closedPth [NeZero n] (t h : Nat → V) (b : Nat → Nat) (f : V → Fin n)
    (q : respects t h (fun i => Fin.ofNat n (b i)) f)
    (pos : ∀ i, 0 < b i) (x : V) (l : Block)
    (ne : l ≠ []) (w : traceWalk t h x l x) : n ≤ wtPth b l := by sorry
theorem threePth [NeZero n] (t h : Nat → V) (b : Nat → Nat) (f : V → Fin n)
    (q : respects t h (fun i => Fin.ofNat n (b i)) f)
    (pos : ∀ i, 0 < b i) (l : Block) (mass : wtPth b l = 3*n)
    (no : noTriplePth b n l)
    (x y z : V) (u v w : Block) (p : l.Perm (u++v++w))
    (a : u ≠ []) (c : v ≠ []) (d : w ≠ [])
    (r : traceWalk t h x u x) (s : traceWalk t h y v y)
    (o : traceWalk t h z w z) : False := by sorry
theorem oppositePth [NeZero n] (t h : Nat → V) (b : Nat → Nat) (f : V → Fin n)
    (q : respects t h (fun i => Fin.ofNat n (b i)) f)
    (pos : ∀ i, 0 < b i) (l : Block) (mass : wtPth b l = 3*n)
    (no : noTriplePth b n l)
    (x y z : V) (a c d u v w : Block)
    (p : l.Perm ((a++c++d)++(u++v++w)))
    (aa : a ≠ []) (cc : c ≠ []) (dd : d ≠ [])
    (r : traceWalk t h x a y) (s : traceWalk t h y c z) (o : traceWalk t h z d x)
    (rr : traceWalk t h x u z) (ss : traceWalk t h z v y) (oo : traceWalk t h y w x) :
    False := by sorry
def beforePth (x y : V) (l : List V) :=
  ∃ u v w : List V, l = u ++ x :: (v ++ y :: w)
theorem inversionPth (u v : List V) (a : u.Nodup) (c : v.Nodup)
    (same : ∀ x, x ∈ u ↔ x ∈ v) (ne : u ≠ v) :
    ∃ x y, beforePth x y u ∧ beforePth y x v := by sorry
def marksPth (t : Nat → V) (p : V → Bool) (l : Block) := (l.map t).filter p
theorem liftMarkPth (t : Nat → V) (p : V → Bool) (l : Block)
    (u v : List V) (x : V) (e : marksPth t p l = u++x::v) :
    ∃ a i w, l = a++i::w ∧ t i=x ∧ marksPth t p a=u ∧ marksPth t p w=v := by sorry
theorem splitBeforePth (t h : Nat → V) (p : V → Bool) (x y z : V)
    (i : Nat) (l : Block) (q : traceWalk t h x (i::l) x)
    (r : beforePth y z (marksPth t p l)) :
    ∃ a c d : Block, i::l = a++c++d ∧ a ≠ [] ∧ c ≠ [] ∧ d ≠ [] ∧
      traceWalk t h x a y ∧ traceWalk t h y c z ∧ traceWalk t h z d x := by sorry
def commonPth [DecidableEq V] (t : Nat → V) (u v : Block) (x : V) :=
  decide (x ∈ u.map t ∧ x ∈ v.map t)
theorem commonOrderPth [DecidableEq V] [NeZero n]
    (t h : Nat → V) (b : Nat → Nat) (f : V → Fin n)
    (q : respects t h (fun i => Fin.ofNat n (b i)) f)
    (pos : ∀ i, 0 < b i) (l : Block) (mass : wtPth b l = 3*n)
    (no : noTriplePth b n l)
    (x : V) (u v : Block) (perm : l.Perm (u++v))
    (a : u ≠ []) (c : v ≠ []) (du : (u.map t).Nodup) (dv : (v.map t).Nodup)
    (r : traceWalk t h x u x) (s : traceWalk t h x v x) :
    marksPth t (commonPth t u v) u = marksPth t (commonPth t u v) v := by sorry
theorem peelPth (t : Nat → V) (p : V → Bool) (l : Block) :
    ∃ a v : Block, l = a++v ∧ marksPth t p a=[] ∧
      (v=[] ∨ ∃ j w, v=j::w ∧ p (t j)=true) := by sorry
def freshPth (t : Nat → V) (p : V → Bool) (l : Block) :=
  l=[] ∨ ∃ i a, l=i::a ∧ p (t i)=true
def legPth (t h : Nat → V) (p : V → Bool) (x y : V) (a : Block) :=
  a ≠ [] ∧ traceWalk t h x a y ∧ p x=true ∧ marksPth t p a.tail=[]
theorem stepPth (t h : Nat → V) (p : V → Bool) (x y : V) (l : Block)
    (tr : traceWalk t h x l y) (r : freshPth t p l) (z : V) (zs : List V)
    (e : marksPth t p l=z::zs) :
    ∃ a v, l=a++v ∧ legPth t h p x (zs.headD y) a ∧
      traceWalk t h (zs.headD y) v y ∧ freshPth t p v ∧ marksPth t p v=zs := by sorry
abbrev PairPth := Block × Block
abbrev PairsPth := List PairPth
def chainPth (t h : Nat → V) (p : V → Bool) (y : V) :
    V → PairsPth → Prop
  | x, [] => x=y
  | x, (a,c)::ps => ∃ z, legPth t h p x z a ∧ legPth t h p x z c ∧ chainPth t h p y z ps
def leftPth (ps : PairsPth) := ps.flatMap Prod.fst
def rightPth (ps : PairsPth) := ps.flatMap Prod.snd
theorem segmentPth (t h : Nat → V) (p : V → Bool) (x y : V) (u v : Block)
    (r : traceWalk t h x u y) (s : traceWalk t h x v y)
    (fu : freshPth t p u) (fv : freshPth t p v)
    (zs : List V) (eu : marksPth t p u=zs) (ev : marksPth t p v=zs) :
    ∃ ps, leftPth ps=u ∧ rightPth ps=v ∧ chainPth t h p y x ps ∧ ps.length=zs.length := by sorry
theorem nonemptyPth (t h : Nat → V) (p : V → Bool) (x y : V) (ps : PairsPth)
    (ch : chainPth t h p y x ps) (d : PairPth) (hd : d ∈ ps) : d.1 ≠ [] ∧ d.2 ≠ [] := by sorry
theorem congruentPth [NeZero n] (t h : Nat → V) (b : Nat → Nat) (f : V → Fin n)
    (q : respects t h (fun i => Fin.ofNat n (b i)) f) (p : V → Bool)
    (x y : V) (ps : PairsPth) (ch : chainPth t h p y x ps) (d : PairPth) (hd : d ∈ ps) :
    wtPth b d.1 % n = wtPth b d.2 % n := by sorry
theorem sizePth (ps : PairsPth) (ne : ∀ d ∈ ps, d.1 ≠ [] ∧ d.2 ≠ []) :
    2*ps.length ≤ (leftPth ps ++ rightPth ps).length := by sorry
theorem gapPth {a c : Nat} (ha : a≤n) (hc : 0<c) (e : a%n=c%n) :
    a=c ∨ a+n≤c := by sorry
def bluePth (b : Nat → Nat) (ps : PairsPth) :=
  ∀ d ∈ ps, wtPth b d.1=wtPth b d.2
def redPth (b : Nat → Nat) (n : Nat) (ps : PairsPth) :=
  ∃ u d v, ps=u++d::v ∧ bluePth b (u++v) ∧ wtPth b d.2=wtPth b d.1+n
theorem classifyPth (b : Nat → Nat) (ps : PairsPth)
    (pos : ∀ d ∈ ps, 0<wtPth b d.2)
    (con : ∀ d ∈ ps, wtPth b d.1%n=wtPth b d.2%n)
    (lo : wtPth b (leftPth ps)≤n) (hn : 0<n) :
    wtPth b (leftPth ps)≤wtPth b (rightPth ps) ∧
    (wtPth b (leftPth ps)=wtPth b (rightPth ps) → bluePth b ps) ∧
    (wtPth b (leftPth ps)+n=wtPth b (rightPth ps) → redPth b n ps) := by sorry
theorem pairedPathsPth [DecidableEq V] [NeZero n]
    (t h : Nat → V) (b : Nat → Nat) (f : V → Fin n)
    (q : respects t h (fun i => Fin.ofNat n (b i)) f)
    (pos : ∀ i, 0 < b i) (l : Block) (no : noTriplePth b n l)
    (x : V) (u v : Block) (perm : l.Perm (u++v))
    (au : wtPth b u=n) (av : wtPth b v=2*n)
    (du : (u.map t).Nodup) (dv : (v.map t).Nodup)
    (r : traceWalk t h x u x) (s : traceWalk t h x v x) :
    ∃ ps, leftPth ps=u ∧ rightPth ps=v ∧ chainPth t h (commonPth t u v) x x ps ∧
      ps.length=(marksPth t (commonPth t u v) u).length ∧
      2*ps.length≤l.length ∧ redPth b n ps := by sorry
theorem injectTailPth (t : Nat → V) (l : Block) (d : (l.map t).Nodup)
    (i j : Nat) (hi : i∈l) (hj : j∈l) (e : t i=t j) : i=j := by sorry
theorem interiorPth [DecidableEq V] (t : Nat → V) (u v : Block)
    (du : (u.map t).Nodup) (dv : (v.map t).Nodup)
    (i j : Nat) (hi : i∈u++v) (hj : j∈u++v)
    (e : t i=t j) (m : commonPth t u v (t i)≠true) : i=j := by sorry
theorem traceUniquePth (t h : Nat → V) (p : V → Bool) (l : Block)
    (uniq : ∀ i j, i∈l → j∈l → t i=t j → p (t i)≠true → i=j)
    (a c : Block) (x y z : V) (r : traceWalk t h x a y) (s : traceWalk t h x c z)
    (ea : marksPth t p a=[]) (ec : marksPth t p c=[])
    (ha : a ⊆ l) (hc : c ⊆ l) (my : p y=true) (mz : p z=true) :
    a=c ∧ y=z := by sorry
theorem legUniquePth [DecidableEq V] (t h : Nat → V) (u v : Block)
    (du : (u.map t).Nodup) (dv : (v.map t).Nodup)
    (i : Nat) (a c : Block) (x y z : V)
    (r : legPth t h (commonPth t u v) x y (i::a))
    (s : legPth t h (commonPth t u v) x z (i::c))
    (ha : i::a ⊆ u++v) (hc : i::c ⊆ u++v)
    (my : commonPth t u v y=true) (mz : commonPth t u v z=true) :
    a=c ∧ y=z := by sorry
variable {α β : Type}
theorem flatSizePth (xs : List α) (f : α → List β) (k : Nat)
    (q : ∀ i∈xs, (f i).length=k) : (xs.flatMap f).length=xs.length*k := by sorry
theorem injMapPth (xs : List α) (f : α → β) (e : ∀ i j, f i=f j → i=j)
    (d : xs.Nodup) : (xs.map f).Nodup := by sorry
theorem flatUniquePth (xs : List α) (f : α → List β) (d : xs.Nodup)
    (r : ∀ x∈xs, (f x).Nodup)
    (u : ∀ i j z, z∈f i → z∈f j → i=j) : (xs.flatMap f).Nodup := by sorry
def ordersPth : Nat → Block → Blocks
  | 0, _ => [[]]
  | k+1, xs => xs.flatMap fun i => (ordersPth k (xs.erase i)).map (i :: ·)
theorem orderCountPth (k : Nat) (xs : Block) (sz : xs.length=k) :
    (ordersPth k xs).length=factorial k := by sorry
theorem orderMemPth (k : Nat) (xs ys : Block) (sz : xs.length=k) :
    ys∈ordersPth k xs ↔ ys.Perm xs := by sorry
theorem orderUniquePth (k : Nat) (xs : Block) (d : xs.Nodup) :
    (ordersPth k xs).Nodup := by sorry
def wordsPth : Blocks → List Blocks
  | [] => [[]]
  | a::xs => (ordersPth a.length a).flatMap fun v => (wordsPth xs).map (v :: ·)
def weightPth (xs : Blocks) := (xs.map fun v => factorial v.length).prod
theorem wordsCountPth (xs : Blocks) : (wordsPth xs).length=weightPth xs := by sorry
def sameBlocksPth : Blocks → Blocks → Prop
  | [], [] => True
  | v::ys, a::xs => v.Perm a ∧ sameBlocksPth ys xs
  | _, _ => False
theorem wordsMemPth (xs ys : Blocks) :
    ys∈wordsPth xs ↔ sameBlocksPth ys xs := by sorry
theorem wordsUniquePth (xs : Blocks) (d : ∀ a∈xs, a.Nodup) : (wordsPth xs).Nodup := by sorry
def blocksPth (r : PairPth) (ps : PairsPth) := (r::ps).flatMap fun d => [d.1,d.2]
def codesPth (r : PairPth) (ps : PairsPth) :=
  (ordersPth ps.length (List.range ps.length)).flatMap fun v =>
    (wordsPth (blocksPth r ps)).map (v :: ·)
theorem codeCountPth (r : PairPth) (ps : PairsPth) :
    (codesPth r ps).length=factorial ps.length * weightPth (blocksPth r ps) := by sorry
theorem codeMemPth (r : PairPth) (ps : PairsPth) (v : Block) (w : Blocks) :
    v::w ∈ codesPth r ps ↔ v.Perm (List.range ps.length) ∧
      sameBlocksPth w (blocksPth r ps) := by sorry
theorem codeUniquePth (r : PairPth) (ps : PairsPth)
    (d : (blocksPth r ps).flatten.Nodup) : (codesPth r ps).Nodup := by sorry
theorem codeSignedPth (r : PairPth) (ps : PairsPth) :
    tot (codesPth r ps) (fun _ => (-1:Int)^(ps.length+1)) =
    (-1:Int)^(ps.length+1) * factorial ps.length * weightPth (blocksPth r ps) := by sorry
theorem extPth (u v : Block) (du : u.Nodup) (dv : v.Nodup)
    (q : ∀ x, x∈u ↔ x∈v) : u.Perm v := by sorry
def insidePth (l a : Block) := l.filter fun i => decide (i∈a)
def outsidePth (l a : Block) := l.filter fun i => !decide (i∈a)
theorem splitPth (l a : Block) (dl : l.Nodup) (da : a.Nodup) (ha : a ⊆ l) :
    l.Perm (a++outsidePth l a) := by sorry
def validCrossPth (b : Nat → Nat) (n : Nat) (l r u v s : Block) :=
  l.Perm (r++u++v++s) ∧ r≠[] ∧ u≠[] ∧ v≠[] ∧ s≠[] ∧
  wtPth b u=wtPth b v ∧ wtPth b s=wtPth b r+n
theorem crossBlocksPth (l a c : Block) (dl : l.Nodup) (da : a.Nodup) (dc : c.Nodup)
    (ha : a ⊆ l) (hc : c ⊆ l) :
    l.Perm (insidePth a c ++ outsidePth a c ++ outsidePth c a ++ outsidePth l (a++c)) ∧
    (insidePth a c ++ outsidePth a c).Perm a ∧
    (insidePth a c ++ outsidePth c a).Perm c := by sorry
theorem crossingPth (b : Nat → Nat) (pos : ∀ i, 0<b i) (l : Block) (dl : l.Nodup)
    (mass : wtPth b l=3*n) (no : noTriplePth b n l)
    (a c : Block) (da : a.Nodup) (dc : c.Nodup)
    (ha : a ⊆ l) (hc : c ⊆ l) (wa : wtPth b a=n) (wc : wtPth b c=n)
    (ne : ¬a.Perm c) :
    validCrossPth b n l (insidePth a c) (outsidePth a c) (outsidePth c a)
      (outsidePth l (a++c)) := by sorry
theorem crossInversePth (b : Nat → Nat) (l r u v s : Block) (dl : l.Nodup)
    (mass : wtPth b l=3*n) (cross : validCrossPth b n l r u v s) :
    wtPth b (r++u)=n ∧ wtPth b (r++v)=n ∧ ¬(r++u).Perm (r++v) ∧
    (insidePth (r++u) (r++v)).Perm r ∧ (outsidePth (r++u) (r++v)).Perm u ∧
    (outsidePth (r++v) (r++u)).Perm v ∧ (outsidePth l ((r++u)++(r++v))).Perm s := by sorry
theorem crossTermPth (l a c : Block) :
    tot (codesPth (insidePth a c, outsidePth l (a++c))
      [(outsidePth a c, outsidePth c a)]) (fun _ => (-1:Int)^2) =
    (factorial (insidePth a c).length : Int) * factorial (outsidePth a c).length *
      factorial (outsidePth c a).length * factorial (outsidePth l (a++c)).length := by sorry
def bothPth : PairsPth → Block
  | [] => []
  | (u,v)::ps => u++(v++bothPth ps)
theorem blueMassPth (b : Nat → Nat) (ps : PairsPth) (eq : bluePth b ps) :
    wtPth b (bothPth ps)=2*wtPth b (leftPth ps) := by sorry
theorem branchBoundPth (b : Nat → Nat) (n : Nat) (r : Block) (ps : PairsPth)
    (d : (r++bothPth ps).Nodup) (eq : bluePth b ps)
    (ne : ∀ a∈ps, a.1≠[]) (mass : wtPth b r + wtPth b (leftPth ps)=n)
    (F : Blocks) (all : ∀ a : Block, a.Nodup → r ⊆ a → a ⊆ r++bothPth ps →
      wtPth b a=n → ∃ c ∈ F, a.Perm c) :
    2^ps.length ≤ F.length := by sorry
theorem orderBoundPth (b : Nat → Nat) (l r s : Block) (ps : PairsPth)
    (dl : l.Nodup) (mass : wtPth b l=3*n)
    (q : l.Perm (s++(r++bothPth ps))) (red : wtPth b s=wtPth b r+n)
    (blue : bluePth b ps) (ne : ∀ a∈ps, a.1≠[]) (F : Blocks)
    (all : ∀ a : Block, a.Nodup → a ⊆ l → wtPth b a=n → ∃ c∈F, a.Perm c) :
    2^ps.length ≤ F.length := by sorry
abbrev SitePth (n : Nat) := Fin n × Nat
def sameOnPth (l : Block) (t h u v : Nat → V) :=
  ∀ i∈l, u i=t i ∧ v i=h i
theorem keepTracePth (l : Block) (t h u v : Nat → V) (x y : V)
    (q : traceWalk t h x l y) (same : sameOnPth l t h u v) : traceWalk u v x l y := by sorry
theorem drawLegPth [NeZero n] (b : Nat → Nat) (l : Block)
    (dl : l.Nodup) (ne : l≠[]) (x y : SitePth n) (e : y.1=x.1+Fin.ofNat n (wtPth b l))
    (t h : Nat → SitePth n)
    (q : respects t h (fun i => Fin.ofNat n (b i)) Prod.fst) :
    ∃ u v : Nat → SitePth n, respects u v (fun i => Fin.ofNat n (b i)) Prod.fst ∧
      (∀ i, i∉l → u i=t i ∧ v i=h i) ∧ traceWalk u v x l y ∧
      ∀ i∈l.tail, (u i).2=i := by sorry
def drawnPth (t h : Nat → SitePth n) (y : SitePth n) : SitePth n → PairsPth → Prop
  | x, [] => x=y
  | x, (a,c)::ps => ∃ z, traceWalk t h x a z ∧ traceWalk t h x c z ∧
      (∀ i∈a, (t i).2=i) ∧ (∀ i∈c.tail, (t i).2=i) ∧ drawnPth t h y z ps
theorem keepDrawPth (ps : PairsPth) (t h u v : Nat → SitePth n)
    (x y : SitePth n) (q : drawnPth t h y x ps) (same : sameOnPth (bothPth ps) t h u v) :
    drawnPth u v y x ps := by sorry
def basePth (ps : PairsPth) (y : SitePth n) (p : Fin n) : SitePth n :=
  match ps with
  | [] => (p,y.2)
  | (a,_)::_ => (p,a.headD 0)
theorem drawChainPth [NeZero n] (b : Nat → Nat) (ps : PairsPth)
    (d : (bothPth ps).Nodup) (ne : ∀ a∈ps, a.1≠[] ∧ a.2≠[])
    (con : ∀ a∈ps, wtPth b a.1%n=wtPth b a.2%n)
    (y : SitePth n) (p : Fin n) (e : y.1=p+Fin.ofNat n (wtPth b (leftPth ps))) :
    ∃ t h : Nat → SitePth n, respects t h (fun i => Fin.ofNat n (b i)) Prod.fst ∧
      drawnPth t h y (basePth ps y p) ps := by sorry
theorem bothPermPth (ps : PairsPth) :
    (bothPth ps).Perm (leftPth ps++rightPth ps) := by sorry
theorem drawnTracePth (t h : Nat → SitePth n) (ps : PairsPth) (x y : SitePth n)
    (g : drawnPth t h y x ps) :
    traceWalk t h x (leftPth ps) y ∧ traceWalk t h x (rightPth ps) y := by sorry
theorem rebuildPth [NeZero n] (b : Nat → Nat) (a c : Block) (ps : PairsPth)
    (d : (bothPth ((a,c)::ps)).Nodup)
    (mass : wtPth b (bothPth ((a,c)::ps))=3*n)
    (ne : ∀ u∈(a,c)::ps, u.1≠[] ∧ u.2≠[])
    (red : wtPth b c=wtPth b a+n) (blue : bluePth b ps) :
    ∃ t h : Nat → SitePth n, ∃ x : SitePth n,
      respects t h (fun i => Fin.ofNat n (b i)) Prod.fst ∧
      drawnPth t h x x ((a,c)::ps) ∧ balanced t h (bothPth ((a,c)::ps)) ∧
      traceWalk t h x (leftPth ((a,c)::ps)++rightPth ((a,c)::ps)) x := by sorry
theorem orderOnePth (a c : Block) :
    tot (codesPth (a,c) []) (fun _ => (-1:Int)^1) =
    -((factorial a.length : Int) * factorial c.length) := by sorry
def cycPth (a : Nat) := factorial (a-1)
theorem slackCyclePth (a : Nat) (ha : 0<a) : cycPth a*a=factorial a := by sorry
theorem splitSlackPth (a c : Nat) (ha : 0<a) (hc : 0<c) :
    cycPth a * (cycPth c*c) = cycPth a * cycPth (c+1) ∧
    cycPth a * (cycPth c*c) * (a*c+a) = factorial a * factorial (c+1) := by sorry
def splitMainPth (n : Nat) (p : Nat × Nat) : Int :=
  (n:Int) * (cycPth p.1 * (cycPth p.2*p.2) : Nat)
def splitLossPth (p : Nat × Nat) : Int :=
  (cycPth p.1 * (cycPth p.2*p.2) * (p.1*p.2+p.1) : Nat)
def splitBasePth (n : Nat) (p : Nat × Nat) : Int :=
  (n:Int) * (cycPth p.1 * cycPth (p.2+1) : Nat) -
    (factorial p.1 * factorial (p.2+1) : Nat)
theorem baseSlackPth (n r : Nat) (hr : 0<r) (splits : List (Nat × Nat))
    (pos : ∀ p∈splits, 0<p.1 ∧ 0<p.2) :
    (factorial r:Int) + tot splits (splitBasePth n) =
    (cycPth r*r : Nat) + tot splits (splitMainPth n) - tot splits splitLossPth := by sorry
def simplePth (t h : Nat → V) (u : Block) :=
  u≠[] ∧ (u.map t).Nodup ∧ ∃ x, traceWalk t h x u x
theorem simpleMassPth [NeZero n] (t h : Nat → V) (b : Nat → Nat)
    (f : V → Fin n) (q : respects t h (fun i => Fin.ofNat n (b i)) f)
    (pos : ∀ i, 0<b i) (u : Block) (a : simplePth t h u) :
    n≤wtPth b u ∧ (wtPth b u=n ∨ 2*n≤wtPth b u) := by sorry
theorem cycleShapePth [NeZero n] (t h : Nat → V) (b : Nat → Nat)
    (f : V → Fin n) (q : respects t h (fun i => Fin.ofNat n (b i)) f)
    (pos : ∀ i, 0<b i) (l : Block) (mass : wtPth b l=3*n)
    (no : noTriplePth b n l) (ws : Blocks) (perm : l.Perm ws.flatten)
    (cy : cycleList t h ws) :
    (∃ u, l.Perm u ∧ simplePth t h u) ∨
    ∃ u v, l.Perm (u++v) ∧ simplePth t h u ∧ simplePth t h v ∧
      wtPth b u=n ∧ wtPth b v=2*n := by sorry
theorem cycleHeadPth (t h : Nat → V) (u : Block) (a : simplePth t h u)
    (i : Nat) (hi : i∈u) : h i∈u.map t := by sorry
theorem meetingPth (t h : Nat → V) (l : Block) (conn : joined t h l)
    (u v : Block) (p : l.Perm (u++v)) (a : simplePth t h u) (c : simplePth t h v) :
    ∃ x, x∈u.map t ∧ x∈v.map t := by sorry
theorem rotatePth (t h : Nat → V) (u : Block) (a : simplePth t h u)
    (x : V) (g : x∈u.map t) :
    ∃ v, u.Perm v ∧ (v.map t).Nodup ∧ traceWalk t h x v x := by sorry
theorem connectedPth [DecidableEq V] [NeZero n] (t h : Nat → V) (b : Nat → Nat)
    (f : V → Fin n) (q : respects t h (fun i => Fin.ofNat n (b i)) f)
    (pos : ∀ i, 0<b i) (l : Block) (mass : wtPth b l=3*n)
    (no : noTriplePth b n l) (bal : balanced t h l) (conn : joined t h l) :
    (∃ u, l.Perm u ∧ simplePth t h u) ∨
    ∃ x ps, l.Perm (leftPth ps++rightPth ps) ∧
      ((leftPth ps).map t).Nodup ∧ ((rightPth ps).map t).Nodup ∧
      chainPth t h (commonPth t (leftPth ps) (rightPth ps)) x x ps ∧
      ps.length=(marksPth t (commonPth t (leftPth ps) (rightPth ps)) (leftPth ps)).length ∧
      2*ps.length≤l.length ∧ redPth b n ps := by sorry
theorem complementPth [NeZero n] (t h : Nat → V) (b : Nat → Nat)
    (f : V → Fin n) (q : respects t h (fun i => Fin.ofNat n (b i)) f)
    (pos : ∀ i, 0<b i) (l a c : Block) (mass : wtPth b l=3*n)
    (no : noTriplePth b n l) (split : l.Perm (a++c)) (wa : wtPth b a=n)
    (bal : balanced t h c) (conn : joined t h c) :
    ∃ u, c.Perm u ∧ simplePth t h u := by sorry
theorem powerPth (b : Nat → Nat) (l : Block) (ps : PairsPth)
    (dl : l.Nodup) (mass : wtPth b l=3*n)
    (q : l.Perm (leftPth ps++rightPth ps)) (red : redPth b n ps)
    (ne : ∀ a∈ps, a.1≠[]) (F : Blocks)
    (all : ∀ a : Block, a.Nodup → a ⊆ l → wtPth b a=n → ∃ c∈F, a.Perm c) :
    2^(ps.length-1) ≤ F.length := by sorry
def splitTermPth (n : Nat) (a : PairPth) : Int :=
  (n:Int) * cycPth a.1.length * cycPth a.2.length
def basicPth (n : Nat) (l : Block) (F : PairsPth) :=
  (cycPth l.length:Int) +
    tot F (fun a => splitTermPth n a - factorial a.1.length * (factorial a.2.length : Int))
def signedWordsPth (r : PairPth) (ps : PairsPth) :=
  tot (codesPth r ps) (fun _ => (-1:Int)^(ps.length+1))
theorem sumCodesPth (n : Nat) (l : Block) (F : PairsPth)
    (higher : List (PairPth × PairsPth)) :
    (cycPth l.length:Int) + tot F (splitTermPth n) + tot F (fun a => signedWordsPth a []) +
      tot higher (fun d => signedWordsPth d.1 d.2) =
    basicPth n l F + tot higher (fun d => (-1:Int)^(d.2.length+1) * factorial d.2.length *
      weightPth (blocksPth d.1 d.2)) := by sorry
end Circle
