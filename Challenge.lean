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
theorem dTot_flat {α β : Type} (l : List α) (g : α → List β) (f : β → Int) :
    tot (l.flatMap g) f = tot l (fun a => tot (g a) f) := by sorry
theorem dTot_congr {α : Type} (l : List α) (f g : α → Int)
    (e : ∀ i ∈ l, f i = g i) : tot l f = tot l g := by sorry
theorem dTot_mul {α : Type} (l : List α) (f : α → Int) (c : Int) :
    tot l (fun i => c * f i) = c * tot l f := by sorry
theorem dTot_add {α : Type} (l : List α) (f g : α → Int) :
    tot l (fun i => f i + g i) = tot l f + tot l g := by sorry
theorem dTot_zero {α : Type} (l : List α) (f : α → Int)
    (e : ∀ i ∈ l, f i = 0) : tot l f = 0 := by sorry
theorem dCut_perm (u : Block) (p : Block × Block) (hp : p ∈ cuts u) :
    u.Perm (p.1 ++ p.2) := by sorry
variable {α : Type} [DecidableEq α]
theorem dCut_counts (x : Nat → α) (u : Block) (p : Block × Block)
    (hp : p ∈ cuts u) (z : α) :
    dCount x u z = dCount x p.1 z + dCount x p.2 z := by sorry
theorem dSame_count (x : Nat → α) (u : Block) (z : α) (h : dSame x u z) (w : α) :
    dCount x u w = if z=w then u.length else 0 := by sorry
open scoped Classical in
omit [DecidableEq α] in
theorem dTerm_cons (x y : Nat → α) (a : Nat) (t h : Block) (ds : DShape) :
    dTerm x y ((a::t,h)::ds) =
    if dSame x t (x a) ∧ dSame y h (x a) then
      dWeight (t.length+1) * dTerm x y ds else 0 := by sorry
theorem dLocal_balanced (x y : Nat → α) (k : Nat) (t h : Block)
    (ds : DShape) (hd : ds ∈ dShapes k t h) (hl : dLocal x y ds) (z : α) :
    dCount x t z = dCount y h z := by sorry
def dBinSum : Nat → (Nat → Int) → Int
  | 0, f => f 0
  | k+1, f => dBinSum k (fun i => f (i+1)) + dBinSum k f
open scoped Classical in
theorem dCut_choose (x : Nat → α) (u : Block) (z : α) (f : Nat → Int) :
    tot (cuts u) (fun p => if dSame x p.1 z then f p.1.length else 0) =
      dBinSum (dCount x u z) f := by sorry
theorem dBin_local (q : Nat) (hq : q ≤ 2) :
    dBinSum q (fun i => dBinSum (q+1) (fun j =>
      if i+1 = j then dWeight (i+1) else 0)) = 1 := by sorry
theorem dTail_counts (x : Nat → α) (a : Nat) (t : Block) (p : Block × Block)
    (hp : p ∈ cuts t) (z : α) :
    dCount x (a::t) z = dCount x (a::p.1) z + dCount x p.2 z := by sorry
theorem dRefinements_one (x y : Nat → α) (k : Nat) (t h : Block)
    (lk : t.length ≤ k)
    (bal : ∀ z, dCount x t z = dCount y h z) (cap : ∀ z, dCount x t z ≤ 3) :
    tot (dShapes k t h) (dTerm x y) = 1 := by sorry
theorem dRefinements_zero (x y : Nat → α) (k : Nat) (t h : Block)
    (bal : ¬ ∀ z, dCount x t z = dCount y h z) :
    tot (dShapes k t h) (dTerm x y) = 0 := by sorry
variable {n : Nat} [NeZero n]
abbrev DStarts (n : Nat) := Nat → Fin n
def dEnd (b : Times) (x : DStarts n) : DStarts n := fun i => x i + Fin.ofNat n (b i)
def dUpd (a : Nat) (p : Fin n) (x : DStarts n) : DStarts n :=
  fun i => if i=a then p else x i
def dFree (n : Nat) [NeZero n] : Block → (DStarts n → Int) → Int
  | [], f => f (fun _ => 0)
  | a::u, f => S fun p => dFree n u (fun x => f (dUpd a p x))
theorem dFree_add (u : Block) (f g : DStarts n → Int) :
    dFree n u (fun x => f x + g x) = dFree n u f + dFree n u g := by sorry
theorem dFree_zero (u : Block) : dFree n u (fun _ => 0) = 0 := by sorry
theorem dFree_tot {β : Type} (u : Block) (l : List β) (f : DStarts n → β → Int) :
    dFree n u (fun x => tot l (f x)) = tot l (fun i => dFree n u (fun x => f x i)) := by sorry
theorem dFree_mul (u : Block) (f : DStarts n → Int) (c : Int) :
    dFree n u (fun x => c * f x) = c * dFree n u f := by sorry
def dFlux (b : Times) (u : Block) (x : DStarts n) (z : Fin n) :=
  tot u (fun i => hit (x i) z - hit (dEnd b x i) z)
theorem dFlux_cons (b : Times) (a : Nat) (u : Block) (ha : a ∉ u)
    (x : DStarts n) (p z : Fin n) :
    dFlux b (a::u) (dUpd a p x) z =
    (hit p z - hit (p + Fin.ofNat n (b a)) z) + dFlux b u x z := by sorry
open scoped Classical in
theorem dBal_free (b : Times) (u : Block) (nd : u.Nodup) (f : Profile n) :
    Bal (u.map fun i => Fin.ofNat n (b i)) f =
    dFree n u (fun x => if ∀ z, f z + dFlux b u x z = 0 then 1 else 0) := by sorry
theorem dFlux_zero (b : Times) (u : Block) (x : DStarts n) :
    (∀ z, dFlux b u x z = 0) ↔ ∀ z, dCount x u z = dCount (dEnd b x) u z := by sorry
theorem dFlux_cap (b : Times) (u : Block) (x : DStarts n)
    (pos : ∀ i, 0 < b i) (mass3 : (u.map b).sum ≤ 3*n)
    (bal : ∀ z, dCount x u z = dCount (dEnd b x) u z) (z : Fin n) :
    dCount x u z ≤ 3 := by sorry
open scoped Classical in
noncomputable def dAssignments (n : Nat) [NeZero n] (b : Times) (u : Block) (ds : DShape) :=
  dFree n u (fun x => if dLocal x (dEnd b x) ds then 1 else 0)
theorem dExpansion (b : Times) (u : Block) (nd : u.Nodup)
    (pos : ∀ i, 0 < b i) (mass3 : (u.map b).sum ≤ 3*n) :
    Bal (u.map fun i => Fin.ofNat n (b i)) (fun _ => (0 : Int)) =
    tot (dShapes u.length u u) (fun ds => dProd ds * dAssignments n b u ds) := by sorry
theorem dUnanchor (as : List Nat) (a : Nat) (m : a + as.sum = 2*n+1) :
    Bal (((a::as) ++ [n-1]).map (Fin.ofNat n)) (fun _ => 0) =
      (n:Int) * placements as (arc (0 : Fin n) a) := by sorry
theorem dCoverage_expansion (b : Times) (u : Block) (nd : u.Nodup)
    (pos : ∀ i, 0 < b i) (as : List Nat) (a : Nat) (m : a + as.sum = 2*n+1)
    (labels : u.map b = (a::as) ++ [n-1]) :
    (n:Int) * placements as (arc (0 : Fin n) a) =
    tot (dShapes u.length u u) (fun ds => dProd ds * dAssignments n b u ds) := by sorry
def dMono {β : Type} (c : Nat → β) (ds : DShape) := dLocal c c ds
def dFlag (r : Block) (i : Nat) : Bool := decide (i ∈ r)
def dConn (r : Block) (ds : DShape) :=
  ∀ c : Nat → Bool, dMono c ds → ∀ i ∈ r, ∀ j ∈ r, c i = c j
theorem dShape_data (k : Nat) (u v : Block) (ds : DShape) (h : ds ∈ dShapes k u v) :
    u.Perm (ds.flatMap Prod.fst) ∧ v.Perm (ds.flatMap Prod.snd) ∧
    ∀ w ∈ ds, w.1 ≠ [] ∧ w.1.length=w.2.length := by sorry
theorem dShape_support (u : Block) (ds : DShape) (hd : ds ∈ dShapes u.length u u)
    (v : DVtx) (hv : v ∈ ds) : v.1 ⊆ u ∧ v.2 ⊆ u := by sorry
theorem dLocal_pair {A B : Type} (x y : Nat → A) (z w : Nat → B) (ds : DShape) :
    dLocal (fun i => (x i,z i)) (fun i => (y i,w i)) ds ↔
      dLocal x y ds ∧ dLocal z w ds := by sorry
theorem dMono_map {A B : Type} (x : Nat → A) (g : A → B) (ds : DShape) (h : dMono x ds) :
    dMono (fun i => g (x i)) ds := by sorry
theorem dMono_eq {A : Type} (x y : Nat → A) (u : Block) (ds : DShape)
    (hd : ds ∈ dShapes u.length u u) (eq : ∀ i ∈ u, x i = y i) (h : dMono x ds) :
    dMono y ds := by sorry
theorem dPerm_pair (u r s : Block) (p : u.Perm (r++s))
    (d : ∀ i ∈ s, i ∉ r) (x y : Nat → α) :
    (u.map (fun i => (dFlag r i,x i))).Perm (u.map (fun i => (dFlag r i,y i))) ↔
    (r.map x).Perm (r.map y) ∧ (s.map x).Perm (s.map y) := by sorry
theorem dColor_cap (b : Times) (u : Block) (x : DStarts n) (c : Nat → α)
    (pos : ∀ i, 0 < b i) (mass3 : (u.map b).sum ≤ 3*n)
    (bal : (u.map fun i => (c i,x i)).Perm (u.map fun i => (c i,dEnd b x i)))
    (z : α × Fin n) : dCount (fun i => (c i,x i)) u z ≤ 3 := by sorry
open scoped Classical in
noncomputable def dRefine (b : Times) (u : Block) (x : DStarts n) (P : DShape → Prop) :=
  tot (dShapes u.length u u) fun ds => if P ds then dTerm x (dEnd b x) ds else 0
open scoped Classical in
theorem dColor_eval (b : Times) (u : Block) (x : DStarts n) (c : Nat → α)
    (pos : ∀ i, 0 < b i) (mass3 : (u.map b).sum ≤ 3*n) :
    dRefine b u x (dMono c) =
      if (u.map fun i => (c i,x i)).Perm (u.map fun i => (c i,dEnd b x i)) then 1 else 0 := by sorry
theorem dRefine_congr (b : Times) (u : Block) (x : DStarts n) (P Q : DShape → Prop)
    (e : ∀ ds ∈ dShapes u.length u u, P ds ↔ Q ds) :
    dRefine b u x P = dRefine b u x Q := by sorry
theorem dRefine_sub (b : Times) (u : Block) (x : DStarts n) (P Q : DShape → Prop) :
    dRefine b u x (fun d => P d ∧ ¬Q d) =
      dRefine b u x P - dRefine b u x (fun d => P d ∧ Q d) := by sorry
theorem dCut_filter (u : Block) (c : Nat → Bool) :
    (u.filter c,u.filter fun i => !c i) ∈ cuts u := by sorry
def dTests (r : Block) :=
  (cuts r).filter fun p => p.1 != [] && p.2 != []
def dNone (l : List (Block × Block)) (ds : DShape) :=
  ∀ p ∈ l, ¬dMono (dFlag p.1) ds
theorem dCut_disjoint (u : Block) (p : Block × Block) (m : p ∈ cuts u)
    (nd : u.Nodup) : ∀ i ∈ p.2, i ∉ p.1 := by sorry
theorem dTests_eq (r : Block) (ds : DShape) (nd : r.Nodup)
    (m : dMono (dFlag r) ds) : dConn r ds ↔ dNone (dTests r) ds := by sorry
theorem dMass_cut (b : Times) (u r s : Block) (p : u.Perm (r++s)) :
    (u.map b).sum = (r.map b).sum + (s.map b).sum := by sorry
theorem dMono_full (r : Block) (ds : DShape) (h : ds ∈ dShapes r.length r r) :
    dMono (dFlag r) ds := by sorry
theorem dFactor_base (b : Times) (u r s : Block) (p : u.Perm (r++s))
    (d : ∀ i ∈ s, i ∉ r) (x : DStarts n) (c : Nat → List Bool)
    (flatS : ∀ i ∈ s, ∀ j ∈ s, c i=c j)
    (pos : ∀ i, 0 < b i) (m : (u.map b).sum ≤ 3*n) :
    dRefine b u x (fun ds => dMono (dFlag r) ds ∧ dMono c ds) =
    dRefine b r x (dMono c) * dRefine b s x (fun _ => True) := by sorry
theorem dFactor_tests (b : Times) (u r s : Block) (p : u.Perm (r++s))
    (d : ∀ i ∈ s, i ∉ r) (x : DStarts n) (c : Nat → List Bool)
    (flatS : ∀ i ∈ s, ∀ j ∈ s, c i=c j)
    (pos : ∀ i, 0 < b i) (m : (u.map b).sum ≤ 3*n)
    (l : List (Block × Block)) (sub : ∀ a ∈ l, a.1 ⊆ r) :
    dRefine b u x (fun ds => (dMono (dFlag r) ds ∧ dMono c ds) ∧ dNone l ds) =
    dRefine b r x (fun ds => dMono c ds ∧ dNone l ds) * dRefine b s x (fun _ => True) := by sorry
theorem dFactor (b : Times) (u r s : Block) (p : u.Perm (r++s))
    (nd : u.Nodup) (x : DStarts n) (pos : ∀ i, 0 < b i) (m : (u.map b).sum ≤ 3*n) :
    dRefine b u x (fun ds => dMono (dFlag r) ds ∧ dConn r ds) =
    dRefine b r x (dConn r) * dRefine b s x (fun _ => True) := by sorry
theorem dCut_eq (u : Block) (p : Block × Block) (c : Nat → Bool)
    (m : p ∈ cuts u) (t : ∀ i ∈ p.1, c i=true) (h : ∀ i ∈ p.2, c i=false) :
    p=(u.filter c,u.filter fun i => !c i) := by sorry
theorem dCuts_nd (u : Block) (nd : u.Nodup) : (cuts u).Nodup := by sorry
theorem dRoot_unique (a : Nat) (u : Block) (nd : (a::u).Nodup)
    (ds : DShape) (hd : ds ∈ dShapes (a::u).length (a::u) (a::u)) :
    ∃ p ∈ cuts u, (dMono (dFlag (a::p.1)) ds ∧ dConn (a::p.1) ds) ∧
      ∀ q ∈ cuts u, (dMono (dFlag (a::q.1)) ds ∧ dConn (a::q.1) ds) → q=p := by sorry
theorem dTot_one {β : Type} (l : List β) (nd : l.Nodup) (p : β → Prop)
    (a : β) (ha : a ∈ l) (pa : p a) (u : ∀ i ∈ l, p i → i=a)
    (f : β → Int) (w : Int) (h : ∀ i ∈ l, p i → f i=w) (z : ∀ i ∈ l, ¬p i → f i=0) :
    tot l f = w := by sorry
theorem dTot_swap {A B : Type} (l : List A) (r : List B) (f : A → B → Int) :
    tot l (fun i => tot r (f i)) = tot r (fun j => tot l (fun i => f i j)) := by sorry
theorem dRefine_split (b : Times) (a : Nat) (u : Block) (nd : (a::u).Nodup)
    (x : DStarts n) (pos : ∀ i, 0 < b i) (m : ((a::u).map b).sum ≤ 3*n) :
    dRefine b (a::u) x (fun _ => True) =
      tot (cuts u) (fun p => dRefine b (a::p.1) x (dConn (a::p.1)) *
        dRefine b p.2 x (fun _ => True)) := by sorry
def dDepends (u : Block) (f : DStarts n → Int) :=
  ∀ x y, (∀ i ∈ u, x i=y i) → f x=f y
theorem dRefine_dep (b : Times) (u : Block) (P : DShape → Prop) :
    dDepends (n:=n) u (fun x => dRefine b u x P) := by sorry
theorem dFree_perm (u v : Block) (p : u.Perm v) (f : DStarts n → Int) :
    dFree n u f = dFree n v f := by sorry
theorem dFree_pair (u v : Block) (d : ∀ i ∈ v, i ∉ u) (f g : DStarts n → Int)
    (hf : dDepends u f) (hg : dDepends v g) :
    dFree n (u++v) (fun x => f x*g x) = dFree n u f * dFree n v g := by sorry
noncomputable def dAll (n : Nat) [NeZero n] (b : Times) (u : Block) :=
  dFree n u (fun x => dRefine b u x (fun _ => True))
noncomputable def dJoined (n : Nat) [NeZero n] (b : Times) (u : Block) :=
  dFree n u (fun x => dRefine b u x (dConn u))
theorem dComponent_product (b : Times) (a : Nat) (u : Block) (nd : (a::u).Nodup)
    (pos : ∀ i, 0 < b i) (m : ((a::u).map b).sum ≤ 3*n) :
    dAll n b (a::u) = tot (cuts u) fun p => dJoined n b (a::p.1) * dAll n b p.2 := by sorry
def dOK (n : Nat) [NeZero n] (b : Times) (ds : DShape) :=
  ∃ x : DStarts n, dLocal x (dEnd b x) ds
open scoped Classical in
noncomputable def dH (n : Nat) [NeZero n] (b : Times) (u : Block) :=
  tot (dShapes u.length u u) fun ds =>
    if dConn u ds ∧ dOK n b ds then dProd ds else 0
theorem dRigid (b : Times) (u : Block) (ds : DShape)
    (k : dConn u ds) (x y : DStarts n) (p : dLocal x (dEnd b x) ds)
    (q : dLocal y (dEnd b y) ds) (a : Nat) (m : a∈u) (e : x a=y a) :
    ∀ i ∈ u, x i=y i := by sorry
theorem dShift (b : Times) (ds : DShape) (ok : dOK n b ds) (a : Nat) (p : Fin n) :
    ∃ x : DStarts n, dLocal x (dEnd b x) ds ∧ x a=p := by sorry
open scoped Classical in
theorem dFree_pick (u : Block) (nd : u.Nodup) (x : DStarts n) :
    dFree n u (fun y => if ∀ i∈u, y i=x i then 1 else 0) = 1 := by sorry
theorem dConnected_assignments (b : Times) (a : Nat) (u : Block)
    (nd : (a::u).Nodup) (ds : DShape) (hd : ds ∈ dShapes (a::u).length (a::u) (a::u))
    (k : dConn (a::u) ds) (ok : dOK n b ds) :
    dAssignments n b (a::u) ds = n := by sorry
theorem dJoined_H (b : Times) (a : Nat) (u : Block) (nd : (a::u).Nodup) :
    dJoined n b (a::u) = (n:Int) * dH n b (a::u) := by sorry
theorem dAll_bal (b : Times) (u : Block) (nd : u.Nodup)
    (pos : ∀ i, 0 < b i) (mass3 : (u.map b).sum ≤ 3*n) :
    dAll n b u = Bal (u.map fun i => Fin.ofNat n (b i)) (fun _ => 0) := by sorry
theorem dSum_mod (b : Times) (u : Block) (x : DStarts n)
    (bal : ∀ z, dCount x u z=dCount (dEnd b x) u z) : n ∣ (u.map b).sum := by sorry
theorem dH_zero (b : Times) (u : Block) (bad : ¬n ∣ (u.map b).sum) : dH n b u=0 := by sorry
theorem dAll_zero (b : Times) (u : Block) (bad : ¬n ∣ (u.map b).sum) :
    dAll n b u=0 := by sorry
def dRemove : Block → (Nat → Block → Int) → Int
  | [], _ => 0
  | a::u, f => f a u + dRemove u (fun b s => f b (a::s))
omit [NeZero n] in
theorem dRemove_sum (u : Block) (f : Fin n → Nat → Block → Int) :
    S (fun x => dRemove u (f x)) = dRemove u (fun b s => S (fun x => f x b s)) := by sorry
theorem dBal_remove (u : Block) (f : Profile n) :
    f 0 * Bal (u.map (Fin.ofNat n)) f =
    dRemove u (fun b s => diffB (s.map (Fin.ofNat n)) f (Fin.ofNat n b)) := by sorry
theorem dRemove_const (u : Block) (f : Nat → Block → Int) (c : Int)
    (h : ∀ b s, u.Perm (b::s) → f b s=c) : dRemove u f = u.length * c := by sorry
theorem dBad_tile (u : Block) (f : Profile n) (m : S f + u.sum = (n:Int))
    (hi : 2 ≤ f 0) : Bal (u.map (Fin.ofNat n)) (D f) = 0 := by sorry
theorem dSimple_count (u : Block) (a : Nat) (ha : 0<a)
    (m : a + u.sum = n) (pos : ∀ i∈u, 0<i) :
    Bal (u.map (Fin.ofNat n)) (dif 0 (Fin.ofNat n a)) = factorial u.length := by sorry
def dC (u : Block) : Int := factorial (u.length-1)
theorem dAll_n (b : Times) (u : Block) (nd : u.Nodup)
    (pos : ∀ i, 0 < b i) (m : (u.map b).sum=n) :
    dAll n b u = (n:Int) * dC u := by sorry
theorem dMass_pos (b : Times) (u : Block) (pos : ∀ i, 0<b i) (ne : u≠[]) :
    0 < (u.map b).sum := by sorry
theorem dAll_main (b : Times) (a : Nat) (u : Block) (nd : (a::u).Nodup)
    (pos : ∀ i, 0 < b i) (m : ((a::u).map b).sum ≤ 3*n) :
    dAll n b (a::u) = (n:Int)*dH n b (a::u) +
      tot (cuts u) fun p => if p.2=[] then 0 else
        (n:Int)*dH n b (a::p.1)*dAll n b p.2 := by sorry
omit [NeZero n] in
theorem dProper_n (b : Times) (r s : Block) (pos : ∀ i, 0<b i)
    (hr : r≠[]) (hs : s≠[]) (lt : (r.map b).sum+(s.map b).sum≤3*n)
    (div : n ∣ (r.map b).sum) : (r.map b).sum=n ∨ (r.map b).sum=2*n := by sorry
theorem dH_n (b : Times) (u : Block) (nd : u.Nodup)
    (pos : ∀ i, 0<b i) (m : (u.map b).sum=n) : dH n b u = dC u := by sorry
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
theorem dTot_filter {A : Type} (l : List A) (f : A → Int) (q : A → Bool) :
    tot (l.filter q) f = tot l (fun i => if q i then f i else 0) := by sorry
theorem dPairC_eq (n : Nat) (b : Times) (a : Nat) (u : Block) :
    dPairC n b (a::u) = tot (cuts u) fun p =>
      if ((a::p.1).map b).sum=n ∧ (p.2.map b).sum=n then dC (a::p.1) * dC p.2 else 0 := by sorry
theorem dQuad_eq (n : Nat) (b : Times) (a : Nat) (u : Block) :
    dQuad n b (a::u) = tot (cuts u) fun p =>
      if ((a::p.1).map b).sum=n then dC (a::p.1) * dPairC n b p.2 else 0 := by sorry
theorem dAll_two (b : Times) (u : Block) (nd : u.Nodup)
    (pos : ∀ i, 0<b i) (m : (u.map b).sum=2*n) :
    dAll n b u = (n:Int)*dH n b u + (n:Int)^2*dPairC n b u := by sorry
theorem dAll_three (b : Times) (u : Block) (nd : u.Nodup)
    (pos : ∀ i, 0<b i) (m : (u.map b).sum=3*n) :
    dAll n b u = (n:Int)*(dH n b u + (n:Int)*dLinear n b u + (n:Int)^2*dQuad n b u) := by sorry
theorem dQuadratic_formula (b : Times) (u : Block) (nd : u.Nodup)
    (pos : ∀ i, 0 < b i) (as : List Nat) (a : Nat) (m : a + as.sum = 2*n+1)
    (labels : u.map b = (a::as) ++ [n-1]) :
    placements as (arc (0 : Fin n) a) =
      dH n b u + (n:Int)*dLinear n b u + (n:Int)^2*dQuad n b u := by sorry
theorem dC_pos (u : Block) : 0 < dC u := by sorry
theorem dQuad_positive (n : Nat) (b : Times) (u : Block) :
    0 < dQuad n b u ↔ dTriples n b u ≠ [] := by sorry
abbrev DVert (ds : DShape) := {v // v∈ds}
abbrev DEdge (u : Block) := {i // i∈u}
def dInc (ds : DShape) (sel : DVtx → Block) (f : Nat → DVert ds) :=
  ∀ v : DVert ds, ∀ i ∈ sel v.val, f i=v
theorem dInc_unique (ds : DShape) (sel : DVtx → Block)
    (nd : (ds.flatMap sel).Nodup) (v w : DVtx) (hv : v∈ds) (hw : w∈ds)
    (i : Nat) (hi : i∈sel v) (hj : i∈sel w) : v=w := by sorry
theorem dInc_exists (ds : DShape) (sel : DVtx → Block) (u : Block)
    (p : u.Perm (ds.flatMap sel)) (nd : u.Nodup) (ne : u≠[]) :
    ∃ f : Nat → DVert ds, dInc ds sel f ∧ ∀ i∈u, i ∈ sel (f i).val := by sorry
theorem dInc_sum (ds : DShape) (sel : DVtx → Block) (u : Block)
    (p : u.Perm (ds.flatMap sel)) (f : Nat → DVert ds) (h : dInc ds sel f)
    (g : DVtx → Int) :
    tot u.attach (fun e => g (f e.val).val) =
    tot ds (fun v => (sel v).length * g v) := by sorry
def dEdgeMap {ds : DShape} (u : Block) (f : Nat → DVert ds) :=
  fun e : DEdge u => f e.val
theorem dGraph_bal (ds : DShape) (u : Block) (hd : ds ∈ dShapes u.length u u)
    (t h : Nat → DVert ds) (ht : dInc ds Prod.fst t) (hh : dInc ds Prod.snd h) :
    balanced (dEdgeMap u t) (dEdgeMap u h) u.attach := by sorry
theorem dGraph_conn (ds : DShape) (u : Block) (hd : ds ∈ dShapes u.length u u)
    (t h : Nat → DVert ds) (ht : dInc ds Prod.fst t) (hh : dInc ds Prod.snd h)
    (k : dConn u ds) : joined (dEdgeMap u t) (dEdgeMap u h) u.attach := by sorry
def dGains (n : Nat) [NeZero n] (b : Times) (u : Block) :=
  fun e : DEdge u => Fin.ofNat n (b e.val)
theorem dGraph_test (ds : DShape) (u : Block) (hd : ds ∈ dShapes u.length u u)
    (t h : Nat → DVert ds) (ht : dInc ds Prod.fst t) (hh : dInc ds Prod.snd h)
    (vt : ∀ i∈u, i∈(t i).val.1) (vh : ∀ i∈u, i∈(h i).val.2)
    (k : dConn u ds) (b : Times) :
    dOK n b ds ↔ simpleTest (dEdgeMap u t) (dEdgeMap u h) (dGains n b u) := by sorry
def dFamily (n m : Nat) (b c : Times) (u : Block) :=
  ∀ r s, u.Perm (r++s) → ((r.map b).sum=n ↔ (r.map c).sum=m)
theorem dFamily_sub (n m : Nat) (b c : Times) (u r s : Block)
    (eq : dFamily n m b c u) (p : u.Perm (r++s)) : dFamily n m b c r := by sorry
theorem dSubset_perm (u v : Block) (nd : v.Nodup) (sub : v ⊆ u) :
    ∃ w, u.Perm (v++w) := by sorry
omit [NeZero n] in
theorem dCycle_F (b : Times) (u r s : Block) (p : u.Perm (r++s))
    (pos : ∀ i, 0<b i) (m : (u.map b).sum=3*n) :
    n ∣ (r.map b).sum ↔ r=[] ∨ s=[] ∨ (r.map b).sum=n ∨ (s.map b).sum=n := by sorry
variable {m : Nat} [NeZero m]
omit [NeZero n] [NeZero m] in
theorem dCycle_equiv (b c : Times) (u : Block) (eq : dFamily n m b c u)
    (pos : ∀ i, 0<b i) (massB : (u.map b).sum=3*n)
    (pos' : ∀ i, 0<c i) (massC : (u.map c).sum=3*m)
    (r : Block) (nd : r.Nodup) (sub : r ⊆ u) :
    n ∣ (r.map b).sum ↔ m ∣ (r.map c).sum := by sorry
theorem dGraph_equiv (b c : Times) (u : Block) (eq : dFamily n m b c u)
    (pos : ∀ i, 0<b i) (massB : (u.map b).sum=3*n)
    (pos' : ∀ i, 0<c i) (massC : (u.map c).sum=3*m)
    (r : Block) (sub : r ⊆ u) (ds : DShape) (t h : Nat → DVert ds) :
    simpleTest (dEdgeMap r t) (dEdgeMap r h) (dGains n b r) ↔
      simpleTest (dEdgeMap r t) (dEdgeMap r h) (dGains m c r) := by sorry
theorem dH_invariant (b c : Times) (u : Block) (eq : dFamily n m b c u)
    (pos : ∀ i, 0<b i) (massB : (u.map b).sum=3*n)
    (pos' : ∀ i, 0<c i) (massC : (u.map c).sum=3*m)
    (r : Block) (nd : r.Nodup) (sub : r ⊆ u) : dH n b r=dH m c r := by sorry
theorem dFirst_perm (u : Block) (p : Block × Block) (h : p∈dFirst u) :
    u.Perm (p.1++p.2) := by sorry
omit [NeZero n] [NeZero m] in
theorem dPairs_invariant (b c : Times) (u : Block) (eq : dFamily n m b c u) :
    dPairs n b u=dPairs m c u := by sorry
omit [NeZero n] [NeZero m] in
theorem dTriples_invariant (b c : Times) (u : Block) (eq : dFamily n m b c u) :
    dTriples n b u=dTriples m c u := by sorry
theorem dCoefficients_invariant (b c : Times) (u : Block) (nd : u.Nodup)
    (eq : dFamily n m b c u)
    (pos : ∀ i, 0<b i) (massB : (u.map b).sum=3*n)
    (pos' : ∀ i, 0<c i) (massC : (u.map c).sum=3*m) :
    dH n b u=dH m c u ∧ dLinear n b u=dLinear m c u ∧ dQuad n b u=dQuad m c u := by sorry
def dLengths (l : Block) : Times := fun i => l[i]?.getD 1
theorem dLengths_map (l : Block) : (List.range l.length).map (dLengths l) = l := by sorry
theorem dLengths_pos (l : Block) (p : ∀ a∈l, 0<a) : ∀ i, 0<dLengths l i := by sorry
theorem dQuadratic_input (a : Nat) (as : Block) (hn : 1<n)
    (lengths : ∀ i∈a::as, 0<i ∧ i<n) (mass : a+as.sum=2*n+1) :
    let l := (a::as)++[n-1]
    let b := dLengths l
    let u := List.range l.length
    placements as (arc (0 : Fin n) a) =
      dH n b u + (n:Int)*dLinear n b u + (n:Int)^2*dQuad n b u ∧
    (0 < dQuad n b u ↔ dTriples n b u ≠ []) := by sorry
theorem dNodup_flat {A B : Type} (l : List A) (nd : l.Nodup) (f : A → List B)
    (single : ∀ a∈l, (f a).Nodup)
    (left : ∀ a∈l, ∀ b∈l, ∀ x∈f a, x∈f b → a=b) : (l.flatMap f).Nodup := by sorry
theorem dCut_recover (u : Block) (nd : u.Nodup) (p q : Block × Block)
    (hp : p∈cuts u) (hq : q∈cuts u) (e : p.1=q.1) : p=q := by sorry
theorem dFirst_nd (u : Block) (nd : u.Nodup) : (dFirst u).Nodup := by sorry
theorem dFirst_recover (u : Block) (nd : u.Nodup) (p q : Block × Block)
    (hp : p∈dFirst u) (hq : q∈dFirst u) (e : p.1=q.1) : p=q := by sorry
theorem dTriples_nd (n : Nat) (b : Times) (u : Block) (nd : u.Nodup) :
    (dTriples n b u).Nodup := by sorry
theorem dShapes_nd (k : Nat) (u v : Block) (nd : u.Nodup) (nv : v.Nodup) :
    (dShapes k u v).Nodup := by sorry
theorem dCuts_swap (u : Block) (f : Block × Block → Int) :
    tot (cuts u) f = tot (cuts u) (fun p => f (p.2,p.1)) := by sorry
theorem dLinear_family (b : Times) (u : Block) (m : (u.map b).sum=3*n) :
    dLinear n b u = tot ((cuts u).filter fun p => (p.1.map b).sum == n)
      (fun p => dC p.1 * dH n b p.2) := by sorry
end Circle
