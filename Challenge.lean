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
def ordProduct {α β γ : Type} (xs : List α) (ys : List β) (f : α → β → γ) :=
  xs.flatMap fun x => ys.map (f x)
theorem ordProduct_mem {α β γ : Type} (xs : List α) (ys : List β) (f : α → β → γ) (z : γ) :
    z ∈ ordProduct xs ys f ↔ ∃ x ∈ xs, ∃ y ∈ ys, f x y = z := by sorry
theorem ordFlat_size {α β : Type} (xs : List α) (f : α → List β) (m : Nat)
    (h : ∀ x ∈ xs, (f x).length = m) : (xs.flatMap f).length = xs.length*m := by sorry
theorem ordProduct_size {α β γ : Type} (xs : List α) (ys : List β) (f : α → β → γ) :
    (ordProduct xs ys f).length = xs.length * ys.length := by sorry
theorem ordMap_unique {α β : Type} {xs : List α} (f : α → β) (h : xs.Nodup)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : (xs.map f).Nodup := by sorry
theorem ordProduct_unique {α β γ : Type} {xs : List α} {ys : List β}
    (f : α → β → γ) (hx : xs.Nodup) (hy : ys.Nodup)
    (inj : ∀ x ∈ xs, ∀ y ∈ ys, ∀ u ∈ xs, ∀ v ∈ ys, f x y = f u v → x = u ∧ y = v) :
    (ordProduct xs ys f).Nodup := by sorry
def ordPerm (xs : Block) := schedules (fun _ => 0) xs (List.replicate xs.length 0)
theorem ordPerm_mem (xs ys : Block) : ys ∈ ordPerm xs ↔ ys.Perm xs := by sorry
theorem ordPerm_unique {xs : Block} (h : xs.Nodup) : (ordPerm xs).Nodup := by sorry
theorem ordPerm_size (xs : Block) : (ordPerm xs).length = factorial xs.length := by sorry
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
theorem ordAlloc_zero (gs : Block) (k : Nat) :
    gs = List.replicate k 0 ↔ gs.length = k ∧ gs.sum = 0 := by sorry
theorem ordAlloc_mem (k t : Nat) (gs : Block) :
    gs ∈ ordAlloc k t ↔ gs.length = k+1 ∧ gs.sum = t := by sorry
theorem ordAlloc_unique (k t : Nat) : (ordAlloc k t).Nodup := by sorry
theorem ordAlloc_size (k t : Nat) :
    (ordAlloc k t).length = ordChoose (t+k) k := by sorry
theorem ordPerm_sum {xs ys : Block} (h : xs.Perm ys) : xs.sum = ys.sum := by sorry
theorem ordSum_perm (a : Times) {xs ys : Block} (h : xs.Perm ys) :
    sigma xs a = sigma ys a := by sorry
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
theorem ordMarch_slack (a : Times) (ys gs : Block) (y : Fin n)
    (h : ys.length = gs.length) :
    (ordMarch a ys gs y).map Prod.snd = gs := by sorry
omit [NeZero n] in
theorem ordAdd_swap (x y z : Fin n) : x+y+z = x+z+y := by sorry
theorem ordAdd_cancel (x y z : Fin n) : x+z=y+z ↔ x=y := by sorry
theorem ordLinks_iff (a : Times) (ys : Block) (w : Walks n) (y z : Fin n) :
    ordLinks a ys w y z ↔
    ys.length = w.length ∧ w = ordMarch a ys (w.map Prod.snd) y ∧
      z + Fin.ofNat n (span w) = y + Fin.ofNat n (sigma ys a) := by sorry
theorem ordClose_iff (a : Times) (i : Nat) (ys : Block) (x : Fin n) (g : Nat) (w : Walks n) :
    ordLinks a ys w (x + Fin.ofNat n (a i)) (x + Fin.ofNat n g) ↔
    ys.length = w.length ∧ w = ordMarch a ys (w.map Prod.snd) (x + Fin.ofNat n (a i)) ∧
      span ((x,g)::w) % n = res n ((i::ys).map a) := by sorry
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
theorem ordBuild_data (a : Times) (i : Nat) (xs ys : Block) (t : Nat) (x : Fin n) (gs : Block)
    (h : ys ∈ ordPerm xs) (u : gs ∈ ordAlloc xs.length t) :
    (ordBuild a i ys (x,gs)).2.map Prod.snd = gs := by sorry
theorem ordCycles_unique (a : Times) (roots : List (Fin n)) (b : Block)
    (hr : roots.Nodup) (hb : b.Nodup) : (ordCycles a roots b).Nodup := by sorry
theorem ordCycles_size (a : Times) (roots : List (Fin n)) (b : Block) (hb : b ≠ []) :
    (ordCycles a roots b).length = roots.length * ordWeight n (b.map a) := by sorry
theorem ordCycles_iff (a : Times) (roots : List (Fin n)) (b : Block) (c : OrdCycle n) :
    c ∈ ordCycles a roots b ↔ ordValid a roots b c ∧ span c.2 < n := by sorry
theorem ordCycles_span (a : Times) (roots : List (Fin n)) (b : Block) (c : OrdCycle n)
    (h : c ∈ ordCycles a roots b) : span c.2 = res n (b.map a) := by sorry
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
theorem ordSets_sound (a : Times) (roots : List (Fin n)) (bs : Blocks) (cs : List (OrdCycle n))
    (h : cs ∈ ordSets a roots bs) :
    ordAll a roots bs cs ∧ ordAmount cs = sigma (bs.map (List.map a)) (res n) := by sorry
theorem ordSets_complete (a : Times) (roots : List (Fin n)) (bs : Blocks) (cs : List (OrdCycle n))
    (h : ordAll a roots bs cs) (small : ordAmount cs < n) : cs ∈ ordSets a roots bs := by sorry
theorem ordSolutions_iff (a : Times) (bs : Blocks) (s : Nat) (hs : s<n) (cs : List (OrdCycle n)) :
    cs ∈ ordSolutions n a bs s ↔ ordAll a [0] bs cs ∧ ordAmount cs = s := by sorry
theorem ordSets_unique (a : Times) (roots : List (Fin n)) (bs : Blocks)
    (hr : roots.Nodup) (hb : bs.flatten.Nodup) : (ordSets a roots bs).Nodup := by sorry
theorem ordSolutions_unique (a : Times) (bs : Blocks) (s : Nat) (hb : bs.flatten.Nodup) :
    (ordSolutions n a bs s).Nodup := by sorry
theorem ordSets_size (a : Times) (bs : Blocks) (hb : ∀ b ∈ bs, b ≠ []) :
    (ordSets a (List.finRange n) bs).length = blockMass n (ordWeight n) (bs.map (List.map a)) := by sorry
theorem ordSolutions_size (a : Times) (bs : Blocks) (s : Nat) (p : bs ≠ [])
    (hb : ∀ b ∈ bs, b ≠ []) :
    (ordSolutions n a bs s).length =
      (unscaled n (ordWeight n) s (bs.map (List.map a))).1 := by sorry
theorem ordCuts_map (a : Times) (xs : Block) :
    (cuts xs).map (fun p => (p.1.map a,p.2.map a)) = cuts (xs.map a) := by sorry
theorem ordParts_map (a : Times) (k : Nat) (xs : Block) :
    (partitions k xs).map (List.map (List.map a)) = partitions k (xs.map a) := by sorry
theorem ordCuts_perm (xs : Block) (p : Block × Block) (h : p ∈ cuts xs) :
    (p.1 ++ p.2).Perm xs := by sorry
theorem ordParts_shape (k : Nat) (xs : Block) (bs : Blocks) (h : bs ∈ partitions k xs) :
    bs.flatten.Perm xs ∧ ∀ b ∈ bs, b ≠ [] := by sorry
def ordMatches (n : Nat) [NeZero n] (a : Times) (xs : Block) (s : Nat) :=
  (partitions xs.length xs).flatMap fun bs => ordSolutions n a bs s
theorem ordMatches_iff (a : Times) (xs : Block) (s : Nat) (hs : s<n) (cs : List (OrdCycle n)) :
    cs ∈ ordMatches n a xs s ↔
      ∃ bs ∈ partitions xs.length xs, ordAll a [0] bs cs ∧ ordAmount cs = s := by sorry
theorem ordMatches_size (a : Times) (xs : Block) (s : Nat) (hne : xs ≠ []) :
    (ordMatches n a xs s).length =
      (sumPairs (partitions (xs.map a).length (xs.map a))
        (unscaled n (ordWeight n) s)).1 := by sorry
theorem ordFlat_unique {α β : Type} (xs : List α) (f : α → List β) (h : xs.Nodup)
    (u : ∀ x ∈ xs, (f x).Nodup)
    (v : ∀ x ∈ xs, ∀ y ∈ xs, ∀ z ∈ f x, z ∈ f y → x=y) :
    (xs.flatMap f).Nodup := by sorry
theorem ordCuts_avoid (xs : Block) (i : Nat) (h : i ∉ xs) (p : Block × Block)
    (m : p ∈ cuts xs) : i ∉ p.1 := by sorry
theorem ordCuts_unique (xs : Block) (h : xs.Nodup) : (cuts xs).Nodup := by sorry
theorem ordCuts_same (xs : Block) (h : xs.Nodup) (p q : Block × Block)
    (u : p ∈ cuts xs) (v : q ∈ cuts xs) (e : p.1.Perm q.1) : p=q := by sorry
theorem ordParts_unique (k : Nat) (xs : Block) (h : xs.Nodup) :
    (partitions k xs).Nodup := by sorry
theorem ordParts_same (a : Times) (roots : List (Fin n)) (k : Nat) (xs : Block) (h : xs.Nodup)
    (bs ds : Blocks) (u : bs ∈ partitions k xs) (v : ds ∈ partitions k xs)
    (cs : List (OrdCycle n)) (b : ordAll a roots bs cs) (d : ordAll a roots ds cs) :
    bs = ds := by sorry
theorem ordMatches_unique (a : Times) (xs : Block) (s : Nat) (h : xs.Nodup) (hs : s < n) :
    (ordMatches n a xs s).Nodup := by sorry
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
theorem ordRotate_perm (xs : Block) : (ordRotate xs).Perm xs := by sorry
theorem ordCuts_reorder (xs ys zs : Block) (h : xs.Perm (ys++zs)) :
    ∃ p ∈ cuts xs, p.1.Perm ys ∧ p.2.Perm zs := by sorry
theorem ordExtract (f : Times) (i z : Nat) (xs : Block) (h : ((i::xs).map f).Perm (z::xs)) :
    ∃ ys vs, xs.Perm (ys++vs) ∧ (i::ys).map f = ys++[z] ∧ (vs.map f).Perm vs := by sorry
theorem ordPath_unique (f : Times) (i z : Nat) (ys zs : Block)
    (p : (i::ys).map f = ys++[z]) (q : (i::zs).map f = zs++[z])
    (u : z ∉ ys) (v : z ∉ zs) : ys=zs := by sorry
theorem ordAt_iff (a : Times) (f : Times) (w : Nat → Fin n × Nat) (i z : Nat) (ys : Block)
    (p : (i::ys).map f = ys++[z]) :
    (∀ j ∈ i::ys, ordAt a f w j) ↔
      ordLinks a ys (ys.map w) ((w i).1 + Fin.ofNat n (a i))
        ((w z).1 + Fin.ofNat n (w z).2) := by sorry
theorem ordEncode (a : Times) (f : Times) (w : Nat → Fin n × Nat) (k : Nat)
    (xs : Block) (roots : List (Fin n)) (b : xs.length ≤ k) (h : (xs.map f).Perm xs)
    (r : ordRoot roots w xs) (e : ∀ i ∈ xs, ordAt a f w i) :
    ∃ bs ∈ partitions k xs, ∃ cs, ordAll a roots bs cs ∧ ordReads f w cs := by sorry
theorem ordDecode (a : Times) (f : Times) (w : Nat → Fin n × Nat) (k : Nat)
    (xs : Block) (roots : List (Fin n)) (bs : Blocks) (cs : List (OrdCycle n))
    (p : bs ∈ partitions k xs) (h : ordAll a roots bs cs) (d : ordReads f w cs) :
    (xs.map f).Perm xs ∧ sigma xs (fun i => (w i).2) = ordAmount cs ∧
      ordRoot roots w xs ∧ ∀ i ∈ xs, ordAt a f w i := by sorry
theorem ordLabelled_iff (a : Times) (xs : Block) (s : Nat) (hs : s<n)
    (f : Times) (w : Nat → Fin n × Nat) :
    ordLabelled a xs s f w ↔ ∃ cs ∈ ordMatches n a xs s, ordReads f w cs := by sorry
theorem ordRepresent {α : Type} [Inhabited α] (xs : Block) (ys : List α)
    (h : xs.Nodup) (l : xs.length=ys.length) :
    ∃ f : Nat → α, xs.map f = ys := by sorry
theorem ordRepresent_all {α β : Type} [Inhabited β] (cs : List α)
    (x : α → Block) (y : α → List β) (h : (cs.flatMap x).Nodup)
    (l : ∀ c ∈ cs, (x c).length = (y c).length) :
    ∃ f : Nat → β, ∀ c ∈ cs, (x c).map f = y c := by sorry
theorem ordValid_shape (a : Times) (roots : List (Fin n)) (b : Block) (c : OrdCycle n)
    (h : ordValid a roots b c) : c.1.Perm b ∧ c.1.length = c.2.length := by sorry
theorem ordAll_shape (a : Times) (roots : List (Fin n)) (bs : Blocks) (cs : List (OrdCycle n))
    (h : ordAll a roots bs cs) :
    (cs.flatMap Prod.fst).Perm bs.flatten ∧ ∀ c ∈ cs, c.1.length = c.2.length := by sorry
theorem ordMatches_shape (a : Times) (xs : Block) (s : Nat) (hs : s<n)
    (cs : List (OrdCycle n)) (m : cs ∈ ordMatches n a xs s) :
    (cs.flatMap Prod.fst).Perm xs ∧ ∀ c ∈ cs, c.1.length = c.2.length := by sorry
theorem ordReads_exists (a : Times) (xs : Block) (s : Nat) (hs : s<n) (d : xs.Nodup)
    (cs : List (OrdCycle n)) (m : cs ∈ ordMatches n a xs s) :
    ∃ f w, ordLabelled a xs s f w ∧ ordReads f w cs := by sorry
theorem ordReads_agree (a : Times) (xs : Block) (s : Nat) (hs : s<n)
    (cs : List (OrdCycle n)) (m : cs ∈ ordMatches n a xs s)
    (f g : Times) (w v : Nat → Fin n × Nat) (p : ordReads f w cs) :
    ordReads g v cs ↔ ∀ i ∈ xs, f i=g i ∧ w i=v i := by sorry
theorem ordRead_head (a : Times) (roots : List (Fin n)) (i : Nat) (xs : Block)
    (f : Times) (w : Nat → Fin n × Nat) (c : OrdCycle n)
    (h : ordValid a roots (i::xs) c)
    (r : c.1.map f = ordRotate c.1 ∧ c.2 = c.1.map w) :
    ∃ ys, ys.Perm xs ∧ (i::ys).map f=ys++[i] ∧ c=(i::ys,(i::ys).map w) := by sorry
theorem ordEncoding_unique (a : Times) (roots : List (Fin n)) (k : Nat) (xs : Block)
    (h : xs.Nodup) (bs ds : Blocks) (u : bs ∈ partitions k xs) (v : ds ∈ partitions k xs)
    (cs es : List (OrdCycle n)) (b : ordAll a roots bs cs) (d : ordAll a roots ds es)
    (f : Times) (w : Nat → Fin n × Nat) (p : ordReads f w cs) (q : ordReads f w es) :
    cs=es := by sorry
theorem ordReads_unique (a : Times) (xs : Block) (s : Nat) (hs : s<n) (d : xs.Nodup)
    (cs es : List (OrdCycle n)) (m : cs ∈ ordMatches n a xs s) (k : es ∈ ordMatches n a xs s)
    (f : Times) (w : Nat → Fin n × Nat) (p : ordReads f w cs) (q : ordReads f w es) :
    cs=es := by sorry
def ordPlacement (a : Times) (xs : Block) (A : Nat → Fin n) :=
  xs.map (fun i => (A i,a i))
theorem ordRecord_iff (a : Times) (xs : Block) (s : Nat) (f : Times) (w : Nat → Fin n × Nat) :
    ordLabelled a xs s f w ↔ ordRoot [0] w xs ∧
      recordD xs (fun i => (w i).1) (ends (ordPlacement a xs (fun i => (w i).1))) s
        (xs.map f) ((xs.map f).map w) := by sorry
theorem ordRecord_lift (a : Times) (xs : Block) (s : Nat) (A : Nat → Fin n)
    (ys : Block) (v : Walks n) (d : xs.Nodup) (r : ordRoot [0] (fun i => (A i,0)) xs)
    (h : recordD xs A (ends (ordPlacement a xs A)) s ys v) :
    ∃ f g : Times, xs.map f=ys ∧ ys.map (fun i => (A i,g i))=v ∧
      ordLabelled a xs s f (fun i => (A i,g i)) := by sorry
theorem ordRecord_success (a : Times) (xs : Block) (s : Nat) (A : Nat → Fin n)
    (ys : Block) (v : Walks n) (hs : s<n) (m : sigma xs a=2*n+s)
    (h : recordD xs A (ends (ordPlacement a xs A)) s ys v) :
    ∀ z, 2 ≤ visits (ordPlacement a xs A) z := by sorry
theorem ordFinRange (r : Nat) : (List.finRange r).map Fin.val = List.range r := by sorry
variable {r s : Nat}
theorem ordLift (a : Times) (A : Nat → Fin n) (hr : 0 < r) (f g : Times)
    (m : ordLabelled a (List.range r) s f (fun i => (A i,g i))) :
    ∃ p : Fin r → Fin r, (∀ i, (p i).val = f i.val) ∧
      admissibleSpl (a ∘ Fin.val) s ⟨0,hr⟩ (A ∘ Fin.val,p,g ∘ Fin.val) := by sorry
def ordF (b : Nat → Fin r) (m : matchingSpl r n) : Times := fun j => (m.2.1 (b j)).val
def ordW (b : Nat → Fin r) (m : matchingSpl r n) := fun j => (m.1 (b j),m.2.2 (b j))
theorem ordLower (hr : 0<r) (b : Nat → Fin r) (e : ∀ i : Fin r, b i.val=i)
    (A : Fin r → Nat) (m : matchingSpl r n) (h : admissibleSpl A s ⟨0,hr⟩ m) :
    ordLabelled (A ∘ b) (List.range r) s (ordF b m) (ordW b m) := by sorry
theorem ordFin_read (hr : 0<r) (b : Nat → Fin r) (e : ∀ i : Fin r, b i.val=i)
    (A : Fin r → Nat) (hs : s<n) (cs : List (OrdCycle n))
    (m : cs ∈ ordMatches n (A ∘ b) (List.range r) s) :
    ∃ u : matchingSpl r n, admissibleSpl A s ⟨0,hr⟩ u ∧ ordReads (ordF b u) (ordW b u) cs := by sorry
theorem ordFin_unique (b : Nat → Fin r) (e : ∀ i : Fin r, b i.val=i) (A : Fin r → Nat)
    (hs : s<n) (cs : List (OrdCycle n)) (h : cs ∈ ordMatches n (A ∘ b) (List.range r) s)
    (u v : matchingSpl r n) (p : ordReads (ordF b u) (ordW b u) cs)
    (q : ordReads (ordF b v) (ordW b v) cs) : u=v := by sorry
theorem ordFin_perm (hr : 0<r) (A : Fin r → Nat) (hs : s<n) (ms : List (matchingSpl r n))
    (h : enumeratesSpl ms (admissibleSpl A s ⟨0,hr⟩))
    (b : Nat → Fin r) (e : ∀ i : Fin r, b i.val=i) :
    ∃ T, (ms.map T).Perm (ordMatches n (A ∘ b) (List.range r) s) ∧
      ∀ u ∈ ms, ordReads (ordF b u) (ordW b u) (T u) := by sorry
theorem ordFin_size (hr : 0<r) (A : Fin r → Nat) (hs : s<n) (ms : List (matchingSpl r n))
    (h : enumeratesSpl ms (admissibleSpl A s ⟨0,hr⟩)) :
    ms.length = (sumPairs (partitions r ((List.finRange r).map A))
      (unscaled n (ordWeight n) s)).1 := by sorry
def ordReanchor (i : Fin r) (m : matchingSpl r n) : matchingSpl r n :=
  (fun j => m.1 j + inv (m.1 i), m.2)
theorem ordReanchor_match (A : Fin r → Nat) (i j : Fin r) (m : matchingSpl r n)
    (h : admissibleSpl A s i m) : admissibleSpl A s j (ordReanchor j m) := by sorry
theorem ordReanchor_back (A : Fin r → Nat) (i j : Fin r) (m : matchingSpl r n)
    (h : admissibleSpl A s i m) : ordReanchor i (ordReanchor j m) = m := by sorry
theorem ordReanchor_enum (A : Fin r → Nat) (i j : Fin r) (ms : List (matchingSpl r n))
    (h : enumeratesSpl ms (admissibleSpl A s i)) :
    enumeratesSpl (ms.map (ordReanchor j)) (admissibleSpl A s j) := by sorry
theorem ordM_exact (A : Fin r → Nat) (anchor : Fin r) (hs : s<n) (ms : List (matchingSpl r n))
    (h : enumeratesSpl ms (admissibleSpl A s anchor)) :
    ms.length = (sumPairs (partitions r ((List.finRange r).map A))
      (unscaled n (ordWeight n) s)).1 := by sorry
theorem ordReanchor_contact (j : Fin r) (m : matchingSpl r n) (t : Fin r × Fin r) :
    contactSpl (ordReanchor j m) t ↔ contactSpl m t := by sorry
theorem ordReanchor_external (j : Fin r) (m : matchingSpl r n) (t : Fin r × Fin r) :
    externalSpl (ordReanchor j m) t ↔ externalSpl m t := by sorry
omit [NeZero n] in
theorem ordFin_orbit (b : Nat → Fin r) (e : ∀ i : Fin r, b i.val=i)
    (m : matchingSpl r n) (i j : Fin r) :
    orbitSpl (ordF b m) i.val j.val ↔ orbitSpl m.2.1 i j := by sorry
theorem ordPath_orbit (f : Times) (i z : Nat) (ys : Block)
    (p : (i::ys).map f=ys++[z]) (j : Nat) (m : j ∈ i::ys) :
    orbitSpl f i j ∧ orbitSpl f j z := by sorry
omit [NeZero n] in
theorem ordMember_unique (cs : List (OrdCycle n)) (nd : (cs.flatMap Prod.fst).Nodup)
    (c d : OrdCycle n) (p : c ∈ cs) (q : d ∈ cs) (i : Nat) (u : i∈c.1) (v : i∈d.1) :
    c=d := by sorry
omit [NeZero n] in
theorem ordReads_orbit (f : Times) (w : Nat → Fin n × Nat) (cs : List (OrdCycle n))
    (read : ordReads f w cs) (nd : (cs.flatMap Prod.fst).Nodup)
    (c d : OrdCycle n) (p : c∈cs) (q : d∈cs) (i j : Nat) (u : i∈c.1) (v : j∈d.1) :
    orbitSpl f i j ↔ c=d := by sorry
omit [NeZero n] in
theorem ordOrbit (b : Nat → Fin r) (e : ∀ i : Fin r, b i.val=i)
    (m : matchingSpl r n) (cs : List (OrdCycle n))
    (d : ordReads (ordF b m) (ordW b m) cs) (nd : (cs.flatMap Prod.fst).Nodup)
    (lt : ∀ k ∈ cs.flatMap Prod.fst, k<r) (c t : OrdCycle n) (hc : c ∈ cs) (ht : t ∈ cs)
    (i j : Nat) (hi : i ∈ c.1) (hj : j ∈ t.1) : orbitSpl m.2.1 (b i) (b j) ↔ c=t := by sorry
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
theorem avd_row_mem (e g : Times) (j : Nat) (xs : List Nat) (a b u : Nat) :
    (a,b,u) ∈ avdRow e g j xs ↔ b = j ∧ a ∈ xs ∧ avdOffset e g a j u := by sorry
theorem avd_list_mem (e g : Times) (xs : List Nat) (ord : xs.Pairwise (· < ·)) (i j u : Nat) :
    (i,j,u) ∈ avdList e g xs ↔ i ∈ xs ∧ j ∈ xs ∧ j < i ∧ avdOffset e g i j u := by sorry
theorem avd_nodup (e g : Times) (xs : List Nat) (ord : xs.Pairwise (· < ·)) :
    (avdList e g xs).Nodup := by sorry
theorem avd_row_bound (e g : Times) (j : Nat) (xs : List Nat) :
    (avdRow e g j xs).length ≤ xs.length * (g j + 1) := by sorry
theorem avd_list_bound (e g : Times) (xs : List Nat) :
    (avdList e g xs).length ≤ xs.length * (xs.length - 1) / 2 +
      (xs.length - 1) * (xs.map g).sum := by sorry
def avdPrior (d e : Times) (i j : Nat) :=
  d i < d j ∨ (d i = d j ∧ e i < e j)
theorem avd_choose_iff (a d e : Times) (ys : List Nat)
    (ord : ys.Pairwise (avdPrior d e)) (ok : ∀ i ∈ ys, a i ≤ d i) :
    choosesFirst a ys (ys.map d) ↔
      ∀ i ∈ ys, ∀ j ∈ ys, j < i → avdPrior d e i j → a j ≤ d i → False := by sorry
variable {n : Nat} [NeZero n]
def avdEnd (A : Nat → Fin n) (g : Times) (i : Nat) := A i + Fin.ofNat n (g i)
def avdHit (A : Nat → Fin n) (g : Times) (q : AvdEq) :=
  avdEnd A g q.1 = A q.2.1 + Fin.ofNat n q.2.2
def avdFree (xs : List Nat) (A : Nat → Fin n) (e g : Times) :=
  ∀ q ∈ avdList e g xs, ¬ avdHit A g q
theorem avd_offset_iff (r : Fin n) (A : Nat → Fin n) (e g : Times) (i j : Nat)
    (cut : clk r (A j) + g j < n) :
    (∃ u, avdOffset e g i j u ∧ avdHit A g (i,j,u)) ↔
    clk r (A j) ≤ clk r (avdEnd A g i) ∧ avdPrior (clk r ∘ avdEnd A g) e i j := by sorry
theorem avd_greedy (r : Fin n) (xs ys : List Nat) (A : Nat → Fin n) (e g : Times)
    (inc : xs.Pairwise (· < ·)) (p : ys.Perm xs)
    (ord : ys.Pairwise (avdPrior (clk r ∘ avdEnd A g) e))
    (cut : ∀ i ∈ xs, clk r (A i) + g i < n) :
    choosesFirst (clk r ∘ A) ys (ys.map (clk r ∘ avdEnd A g)) ↔ avdFree xs A e g := by sorry
omit [NeZero n] in
theorem avd_sort (xs : List Nat) (d : Times) (nd : xs.Nodup) :
    ∃ js, List.Perm js xs ∧ js.Pairwise (avdPrior d id) ∧ orderedD (js.map d) := by sorry
omit [NeZero n] in
theorem avd_assign (ys vs : List Nat) (nd : ys.Nodup) (sz : ys.length = vs.length) :
    ∃ f : Times, ys.map f = vs := by sorry
def avdWalk (ys : List Nat) (A : Nat → Fin n) (g : Times) : Walks n :=
  ys.map (fun i => (A i,g i))
def avdMatch (xs : List Nat) (A E : Nat → Fin n) (s : Nat) (e g : Times) :=
  (xs.map e).Perm xs ∧ (xs.map g).sum = s ∧ ∀ i ∈ xs, avdEnd A g i = E (e i)
theorem avd_record (xs ys js : List Nat) (A E : Nat → Fin n) (s : Nat) (e g : Times)
    (p : ys.Perm xs) (q : js.Perm xs) (m : ys.map e = js) :
    avdMatch xs A E s e g ↔ recordD xs A (js.map E) s ys (avdWalk ys A g) := by sorry
theorem avd_pool (xs : List Nat) (A E : Nat → Fin n) (s : Nat) (hs : s < n)
    (nd : xs.Nodup) (w : Walks n) (m : span w = s)
    (st : (w.map Prod.fst).Perm (xs.map A)) (en : (ends w).Perm (xs.map E)) :
    ∃ (r : Fin n) (js : List Nat), js.Perm xs ∧ js.Pairwise (avdPrior (clk r ∘ E) id) ∧
      (∀ ys v, recordD xs A (js.map E) s ys v → ∀ p ∈ v, clk r p.1 + p.2 < n) ∧
      ∃ ys v, recordD xs A (js.map E) s ys v ∧
        choosesFirst (clk r ∘ A) ys (js.map (clk r ∘ E)) := by sorry
theorem avd_labeled (r : Fin n) (xs ys js : List Nat) (A E : Nat → Fin n) (s : Nat)
    (e g : Times) (inc : xs.Pairwise (· < ·)) (p : ys.Perm xs)
    (q : js.Perm xs) (m : ys.map e = js) (h : avdMatch xs A E s e g)
    (ord : js.Pairwise (avdPrior (clk r ∘ E) id))
    (cut : ∀ zs v, recordD xs A (js.map E) s zs v → ∀ b ∈ v, clk r b.1 + b.2 < n) :
    choosesFirst (clk r ∘ A) ys (js.map (clk r ∘ E)) ↔ avdFree xs A e g := by sorry
omit [NeZero n] in
theorem avd_walk_recover (ys : List Nat) (A : Nat → Fin n) (g : Times) (w : Walks n)
    (h : w.map Prod.fst = ys.map A) (k : ys.map g = w.map Prod.snd) :
    avdWalk ys A g = w := by sorry
theorem avd_canonical (xs : List Nat) (A E : Nat → Fin n) (s : Nat) (hs : s < n)
    (inc : xs.Pairwise (· < ·)) (w : Walks n) (m : span w = s)
    (st : (w.map Prod.fst).Perm (xs.map A)) (en : (ends w).Perm (xs.map E)) :
    ∃ e g, avdMatch xs A E s e g ∧ avdFree xs A e g ∧
      ∀ f h, avdMatch xs A E s f h → avdFree xs A f h →
        ∀ i ∈ xs, f i = e i ∧ h i = g i := by sorry
theorem avd_coverage (r : Nat) (A : Nat → Fin n) (a : Times) (s : Nat)
    (hs : s < n) (mass : ((List.range r).map a).sum = 2*n+s) :
    (∀ v, 2 ≤ visits (avdWalk (List.range r) A a) v) ↔
    ∃ e g, avdMatch (List.range r) A (avdEnd A a) s e g ∧ avdFree (List.range r) A e g ∧
      ∀ f h, avdMatch (List.range r) A (avdEnd A a) s f h → avdFree (List.range r) A f h →
        ∀ i < r, f i = e i ∧ h i = g i := by sorry
theorem avd_subsets_mem (qs t : List AvdEq) :
    t ∈ subsSV qs ↔ t.Sublist qs := by sorry
theorem avd_subsets_unique (qs : List AvdEq) (nd : qs.Nodup) :
    (subsSV qs).Nodup := by sorry
theorem avd_terms_bound (r s : Nat) (e g : Times) (mass : ((List.range r).map g).sum = s) :
    (subsSV (avdList e g (List.range r))).length ≤ 2^(r*(r-1)/2 + (r-1)*s) := by sorry
def avdRead (xs : Block) (i : Nat) : Nat := xs[i]?.getD 0
theorem avd_read (xs : Block) (r : Nat) (h : xs.length = r) :
    (List.range r).map (avdRead xs) = xs := by sorry
theorem avd_read_map (r : Nat) (f : Times) (i : Nat) (hi : i ∈ List.range r) :
    avdRead ((List.range r).map f) i = f i := by sorry
def avdCandidates (k s : Nat) : List (Block × Block) :=
  ordProduct (ordPerm (List.range (k+1))) (ordAlloc k s) Prod.mk
theorem avd_candidates_mem (k s : Nat) (q : Block × Block) :
    q ∈ avdCandidates k s ↔ q.1.Perm (List.range (k+1)) ∧ q.2.length = k+1 ∧ q.2.sum = s := by sorry
theorem avd_candidates_unique (k s : Nat) : (avdCandidates k s).Nodup := by sorry
theorem avd_candidates_data (k s : Nat) (q : Block × Block) (h : q ∈ avdCandidates k s) :
    (List.range (k+1)).map (avdRead q.1) = q.1 ∧
    (List.range (k+1)).map (avdRead q.2) = q.2 ∧
    q.1.Perm (List.range (k+1)) ∧ q.2.sum = s := by sorry
def avdForbidden (k : Nat) (q : Block × Block) :=
  avdList (avdRead q.1) (avdRead q.2) (List.range (k+1))
theorem avd_bound (k s : Nat) :
    sigma (avdCandidates k s) (fun q => (subsSV (avdForbidden k q)).length) ≤
      factorial (k+1) * ordChoose (s+k) k * 2^((k+1)*k/2 + k*s) := by sorry
theorem avd_candidate (k s : Nat) (q : Block × Block) (h : q ∈ avdCandidates k s) :
    ((List.range (k+1)).map (avdRead q.1)).Perm (List.range (k+1)) ∧
    ((List.range (k+1)).map (avdRead q.2)).sum = s := by sorry
theorem avd_match_coverage (r : Nat) (A : Nat → Fin n) (a : Times) (s : Nat)
    (hs : s < n) (mass : ((List.range r).map a).sum = 2*n+s) (e g : Times)
    (h : avdMatch (List.range r) A (avdEnd A a) s e g) :
    ∀ v, 2 ≤ visits (avdWalk (List.range r) A a) v := by sorry
theorem avd_reindex (r : Nat) (A E : Nat → Fin n) (s : Nat) (e g : Times)
    (h : avdMatch (List.range r) A E s e g) (a : avdFree (List.range r) A e g) :
    let f := avdRead ((List.range r).map e)
    let u := avdRead ((List.range r).map g)
    avdMatch (List.range r) A E s f u ∧ avdFree (List.range r) A f u := by sorry
theorem avd_placement (k s : Nat) (a : Times) (A : Nat → Fin n) (hs : s < n)
    (mass : ((List.range (k+1)).map a).sum = 2*n+s) :
    markSV ((∀ v, 2 ≤ visits (avdWalk (List.range (k+1)) A a) v) ∧ A 0 = 0) =
    tot (avdCandidates k s) (fun q => markSV
      ((avdMatch (List.range (k+1)) A (avdEnd A a) s (avdRead q.1) (avdRead q.2) ∧ A 0 = 0) ∧
        avdFree (List.range (k+1)) A (avdRead q.1) (avdRead q.2))) := by sorry
theorem avd_sum (k s : Nat) (a : Times) (l : List (Nat → Fin n)) (hs : s < n)
    (mass : ((List.range (k+1)).map a).sum = 2*n+s) :
    tot l (fun A => markSV ((∀ v, 2 ≤ visits (avdWalk (List.range (k+1)) A a) v) ∧ A 0 = 0)) =
    tot (avdCandidates k s) (fun q => tot l (fun A => markSV
      ((avdMatch (List.range (k+1)) A (avdEnd A a) s (avdRead q.1) (avdRead q.2) ∧ A 0 = 0) ∧
        avdFree (List.range (k+1)) A (avdRead q.1) (avdRead q.2)))) := by sorry
theorem avd_inverse (xs : Block) (f : Times) (nd : xs.Nodup) (p : (xs.map f).Perm xs) :
    ∃ e : Times, (xs.map e).Perm xs ∧ ∀ i ∈ xs, e (f i) = i ∧ f (e i) = i := by sorry
theorem avd_from_ord (r : Nat) (A : Nat → Fin n) (a : Times) (s : Nat) (f g : Times)
    (m : ordLabelled a (List.range r) s f (fun i => (A i, g i))) :
    ∃ e, avdMatch (List.range r) A (avdEnd A a) s e g ∧
      ∀ i ∈ List.range r, e (f i) = i ∧ f (e i) = i := by sorry
theorem avd_ord (r : Nat) (A : Nat → Fin n) (a : Times) (s : Nat) (hs : s < n)
    (mass : ((List.range r).map a).sum = 2*n+s) (root : A 0 = 0) :
    (∀ v, 2 ≤ visits (avdWalk (List.range r) A a) v) ↔
      ∃ f g : Times, ordLabelled a (List.range r) s f (fun i => (A i, g i)) := by sorry
theorem avd_free_disjoint (r : Nat) (A : Nat → Fin n) (e g : Times)
    (h : ∀ i < r, ∀ j < r, i ≠ j → ¬meetsPool (A i,g i) (A j,g j)) :
    avdFree (List.range r) A e g := by sorry
theorem avd_ord_unique (r : Nat) (A : Nat → Fin n) (a : Times) (s : Nat) (hs : s < n)
    (mass : ((List.range r).map a).sum = 2*n+s)
    (free : ∀ f g : Times, ordLabelled a (List.range r) s f (fun i => (A i, g i)) →
      ∀ i < r, ∀ j < r, i ≠ j → ¬meetsPool (A i,g i) (A j,g j)) (f g h u : Times)
    (m : ordLabelled a (List.range r) s f (fun i => (A i, g i)))
    (p : ordLabelled a (List.range r) s h (fun i => (A i, u i))) :
    ∀ i < r, f i = h i ∧ g i = u i := by sorry
theorem avd_ie (k s : Nat) (a : Times) (l : List (Nat → Fin n)) (hs : s < n)
    (mass : ((List.range (k+1)).map a).sum = 2*n+s) :
    tot l (fun A => markSV ((∀ v, 2 ≤ visits (avdWalk (List.range (k+1)) A a) v) ∧ A 0 = 0)) =
    tot (avdCandidates k s) (fun q => tot (subsSV (avdForbidden k q)) (fun t =>
      (-1:Int)^t.length * tot l (fun A => markSV
        ((avdMatch (List.range (k+1)) A (avdEnd A a) s (avdRead q.1) (avdRead q.2) ∧ A 0 = 0) ∧
          ∀ b ∈ t, avdHit A (avdRead q.2) b)))) := by sorry
end Circle
