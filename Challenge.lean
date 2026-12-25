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
variable {V E A : Type} {r s n m : Nat}
def shortResT (r s n m : Nat) (a b : Times) :=
  ∀ xs : List Nat, xs.Nodup → xs ⊆ List.range r → ∀ u ≤ s,
    (xs.map a).sum % n = u ↔ (xs.map b).sum % m = u
def weightResT (n : Nat) [NeZero n] (a : Times) (label : E → Option Nat) (e : E) : Fin n :=
  match label e with
  | none => inv 1
  | some i => Fin.ofNat n (a i)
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
abbrev VtxPT (k : Nat) (g : Times) := {p : Nat × Nat // p.1 < k+1 ∧ p.2 ≤ g p.1}
def ptPT (k : Nat) (g : Times) (i u : Nat) : VtxPT k g :=
  ⟨(i % (k+1), min u (g (i % (k+1)))), Nat.mod_lt _ (Nat.succ_pos _), Nat.min_le_right _ _⟩
def tailPT (k : Nat) (e g : Times) (z : VtxPT k g) : VtxPT k g :=
  if z.val.2 = g z.val.1 then ptPT k g (e z.val.1) 0 else ptPT k g z.val.1 (z.val.2+1)
def labPT (k : Nat) (e g : Times) (z : VtxPT k g) : Option Nat :=
  if z.val.2 = g z.val.1 then some (e z.val.1) else none
def rowPT (k : Nat) (g : Times) (i : Nat) :=
  (List.range (g i+1)).map (ptPT k g i)
def backPT (k : Nat) (g : Times) (xs : List Nat) :=
  xs.flatMap (fun i => (List.range (g i)).map (ptPT k g i))
variable {s n m : Nat} {A : Type}
end Circle
namespace Circle
variable {n : Nat} [NeZero n]
def domainPos (k : Nat) (x : Nat → Fin n) := ∀ i, k+1 ≤ i → x i = 0
def consPos (a : Fin n) (x : Nat → Fin n) (i : Nat) :=
  if i=0 then a else x (i-1)
end Circle
namespace Circle
variable {n m : Nat} [NeZero n] [NeZero m]
def liftPC (k : Nat) (g : Times) (x : Nat → Fin n) (z : VtxPT k g) :=
  x z.val.1 + Fin.ofNat n z.val.2
def readPC (k : Nat) (g : Times) (f : VtxPT k g → Fin n) (i : Nat) :=
  if i < k+1 then f (ptPT k g i 0) else 0
def leftPC (k : Nat) (g : Times) (z : AvdEq) := ptPT k g z.1 (g z.1)
def rightPC (k : Nat) (g : Times) (z : AvdEq) := ptPT k g z.2.1 z.2.2
def chartPC (k : Nat) (e g : Times) (ys : List AvdEq) (free : List (VtxPT k g)) :=
  rootsSV (endSV (tailPT k e g) (leftPC k g) (rightPC k g) ys)
    (endSV id (rightPC k g) (leftPC k g) ys) (ptPT k g 0 0::free)
def testPC (n : Nat) [NeZero n] (k : Nat) (a e g : Times) (ys : List AvdEq) :=
  simpleTest (endSV (tailPT k e g) (leftPC k g) (rightPC k g) ys)
    (endSV id (rightPC k g) (leftPC k g) ys)
    (dispSV (weightResT n a (labPT k e g)) ys)
abbrev ChartPC (k : Nat) :=
  (y : Block × Block) → List AvdEq → List (VtxPT k (avdRead y.2))
def validPC (k s : Nat) (T : ChartPC k) :=
  ∀ y ∈ avdCandidates k s, ∀ ys, chartPC k (avdRead y.1) (avdRead y.2) ys (T y ys)
abbrev PolyPC := List (Int × Nat)
def valuePC (z : Int) (l : PolyPC) := tot l (fun p => p.1 * z^p.2)
noncomputable def termsPC (n : Nat) [NeZero n] (k s : Nat) (a : Times)
    (T : ChartPC k) : PolyPC :=
  (avdCandidates k s).flatMap fun y =>
    (subsSV (avdForbidden k y)).map fun ys =>
      ((-1:Int)^ys.length * markSV (testPC n k a (avdRead y.1) (avdRead y.2) ys),
        (T y ys).length)
end Circle
namespace Circle
variable {r n s : Nat}
def layersLD (p : Fin r → Fin r) (c : Nat) :=
  ∃ l : List (Fin r), l.length=c ∧ l.Nodup ∧
    (∀ x∈l, ∀ y∈l, orbitSpl p x y → x=y) ∧
    (∀ z, ∃ x∈l, orbitSpl p x z)
def feasibleLD (n s c : Nat) (xs : Block) :=
  ∃ bs ∈ partitions xs.length xs, bs.length=c ∧ sigma bs (res n)=s
def weightSumLD (n s c : Nat) (xs : Block) :=
  sigma ((partitions xs.length xs).filter (fun bs => decide (bs.length=c)))
    (fun bs => if sigma bs (res n)=s then (bs.map (ordWeight n)).prod else 0)
theorem layers_uniqueLD (p : Fin r → Fin r) {c d : Nat}
    (h : layersLD p c) (k : layersLD p d) : c=d := by sorry
theorem ordAll_infoLD [NeZero n] (a : Times) (roots : List (Fin n)) (bs : Blocks)
    (cs : List (OrdCycle n)) (h : ordAll a roots bs cs) :
    cs.length = bs.length ∧ ∀ c ∈ cs, c.1 ≠ [] := by sorry
def headLD (c : OrdCycle n) := c.1.headD 0
theorem head_memLD (c : OrdCycle n) (h : c.1 ≠ []) : headLD c ∈ c.1 := by sorry
theorem cycles_uniqueLD (cs : List (OrdCycle n)) (nd : (cs.flatMap Prod.fst).Nodup)
    (h : ∀ c ∈ cs, c.1 ≠ []) : cs.Nodup := by sorry
theorem read_layersLD (b : Nat → Fin r) (e : ∀ i : Fin r, b i.val=i)
    (m : matchingSpl r n) (cs : List (OrdCycle n))
    (d : ordReads (ordF b m) (ordW b m) cs)
    (p : (cs.flatMap Prod.fst).Perm (List.range r)) (h : ∀ c ∈ cs, c.1 ≠ []) :
    layersLD m.2.1 cs.length := by sorry
theorem match_layersLD [NeZero n] (a : Times) (hs : s<n)
    (b : Nat → Fin r) (e : ∀ i : Fin r, b i.val=i)
    (m : matchingSpl r n) (cs : List (OrdCycle n)) (v : cs∈ordMatches n a (List.range r) s)
    (d : ordReads (ordF b m) (ordW b m) cs) (c : Nat) :
    layersLD m.2.1 c ↔ cs.length=c := by sorry
theorem flat_filterLD {α β : Type} (xs : List α) (f : α → List β)
    (p : α → Bool) (q : β → Bool) (h : ∀ x ∈ xs, ∀ y ∈ f x, q y=p x) :
    (xs.flatMap f).filter q = (xs.filter p).flatMap f := by sorry
theorem match_sizeLD (n : Nat) [NeZero n] (a : Times) (xs : Block) (s c : Nat)
    (hs : s<n) (hne : xs ≠ []) :
    ((ordMatches n a xs s).filter (fun cs => decide (cs.length=c))).length =
      (sumPairs ((partitions (xs.map a).length (xs.map a)).filter (fun bs => decide (bs.length=c)))
        (unscaled n (ordWeight n) s)).1 := by sorry
theorem weight_scaleLD (n s c : Nat) (xs : Block) :
    (sumPairs ((partitions xs.length xs).filter (fun bs => decide (bs.length=c)))
      (unscaled n (ordWeight n) s)).1 = n^(c-1) * weightSumLD n s c xs := by sorry
open scoped Classical in
theorem layers_sumLD [NeZero n] (A : Fin r → Nat) (anchor : Fin r) (hs : s<n)
    (ms : List (matchingSpl r n)) (h : enumeratesSpl ms (admissibleSpl A s anchor)) (c : Nat) :
    (ms.filter (fun m => decide (layersLD m.2.1 c))).length =
      (sumPairs ((partitions r ((List.finRange r).map A)).filter (fun bs => decide (bs.length=c)))
        (unscaled n (ordWeight n) s)).1 := by sorry
open scoped Classical in
theorem layers_countLD [NeZero n] (A : Fin r → Nat) (anchor : Fin r) (hs : s<n)
    (ms : List (matchingSpl r n)) (h : enumeratesSpl ms (admissibleSpl A s anchor)) (c : Nat) :
    (ms.filter (fun m => decide (layersLD m.2.1 c))).length =
      n^(c-1) * weightSumLD n s c ((List.finRange r).map A) := by sorry
theorem weight_blockLD (n : Nat) (b : Block) : 0 < ordWeight n b := by sorry
theorem weight_prodLD (n : Nat) (bs : Blocks) : 0 < (bs.map (ordWeight n)).prod := by sorry
theorem weight_posLD (n s c : Nat) (xs : Block) :
    0 < weightSumLD n s c xs ↔ feasibleLD n s c xs := by sorry
open scoped Classical in
theorem layers_posLD [NeZero n] (A : Fin r → Nat) (anchor : Fin r) (hs : s<n)
    (ms : List (matchingSpl r n)) (h : enumeratesSpl ms (admissibleSpl A s anchor)) (c : Nat) :
    0 < (ms.filter (fun m => decide (layersLD m.2.1 c))).length ↔
      feasibleLD n s c ((List.finRange r).map A) := by sorry
theorem feasible_iffLD [NeZero n] (A : Fin r → Nat) (anchor : Fin r) (hs : s<n) (c : Nat) :
    feasibleLD n s c ((List.finRange r).map A) ↔
      ∃ m : matchingSpl r n, admissibleSpl A s anchor m ∧ layersLD m.2.1 c := by sorry
theorem match_feasibleLD [NeZero n] (A : Fin r → Nat) (anchor : Fin r) (hs : s<n)
    (m : matchingSpl r n) (h : admissibleSpl A s anchor m) (c : Nat) (l : layersLD m.2.1 c) :
    feasibleLD n s c ((List.finRange r).map A) := by sorry
end Circle
namespace Circle
variable {r n s c : Nat}
theorem splitMaxLD (p : Fin r → Fin r) (perm : ((List.finRange r).map p).Perm (List.finRange r))
    (layers : layersLD p c) (i j : Fin r) (ne : i≠j) (same : orbitSpl p i j) :
    layersLD (spliceSpl p i j) (c+1) := by sorry
theorem boundMaxLD (xs : Block) (hs : s<n) (mass : xs.sum=2*n+s)
    (pos : ∀ a ∈ xs, 0<a) (f : feasibleLD n s c xs) : c ≤ s+2 := by sorry
theorem oneMaxLD (xs : Block) (hs : s<n) (mass : xs.sum=2*n+s) :
    feasibleLD n s 1 xs := by sorry
theorem existsMaxLD (xs : Block) (hs : s<n) (mass : xs.sum=2*n+s)
    (pos : ∀ a ∈ xs, 0<a) :
    ∃ p, 0<p ∧ p≤s+2 ∧ feasibleLD n s p xs ∧ ∀ d, feasibleLD n s d xs → d≤p := by sorry
theorem switchedMaxLD [NeZero n] (A : Fin r → Nat) (anchor : Fin r) (hs : s<n)
    (m : matchingSpl r n) (ok : admissibleSpl A s anchor m) (layers : layersLD m.2.1 c)
    (t : Fin r × Fin r) (contact : contactSpl m t) (same : orbitSpl m.2.1 t.1 t.2) :
    ∃ m' : matchingSpl r n, m'.1=m.1 ∧ admissibleSpl A s anchor m' ∧ layersLD m'.2.1 (c+1) := by sorry
theorem externalMaxLD [NeZero n] (A : Fin r → Nat) (anchor : Fin r) (hs : s<n)
    (m : matchingSpl r n) (ok : admissibleSpl A s anchor m) (layers : layersLD m.2.1 c)
    (no : ¬feasibleLD n s (c+1) ((List.finRange r).map A))
    (t : Fin r × Fin r) (contact : contactSpl m t) : ¬orbitSpl m.2.1 t.1 t.2 := by sorry
theorem witnessMaxLD [NeZero n] (A : Fin r → Nat) (anchor : Fin r) (hs : s<n)
    (mass : sigma (List.finRange r) A = 2*n+s) (pos : ∀ i, 0<A i) :
    ∃ p, 0<p ∧ p-1≤s+1 ∧ feasibleLD n s p ((List.finRange r).map A) ∧
      (∀ d, feasibleLD n s d ((List.finRange r).map A) → d≤p) ∧
      0 < weightSumLD n s p ((List.finRange r).map A) ∧
      ∃ m : matchingSpl r n, admissibleSpl A s anchor m ∧ layersLD m.2.1 p ∧
        ∀ t, contactSpl m t → ¬orbitSpl m.2.1 t.1 t.2 := by sorry
end Circle
namespace Circle
variable {k n : Nat} {g : Times}
def valOB (z : VtxPT k g) : Fin (k+1) := ⟨z.val.1,z.property.1⟩
theorem labelOB (k : Nat) (g : Times) (i : Fin (k+1)) (u : Nat) (hu : u ≤ g i.val) :
    valOB (ptPT k g i.val u) = i := by sorry
theorem inverseOB (k : Nat) (e : Times)
    (ep : ((List.range (k+1)).map e).Perm (List.range (k+1))) :
    ∃ p : Fin (k+1) → Fin (k+1), ∀ i, e (p i).val = i.val := by sorry
theorem permOB (k : Nat) (e : Times) (p : Fin (k+1) → Fin (k+1))
    (ep : ((List.range (k+1)).map e).Perm (List.range (k+1)))
    (inv : ∀ i, e (p i).val = i.val) :
    ((List.finRange (k+1)).map p).Perm (List.finRange (k+1)) := by sorry
theorem downOB (k : Nat) (e g : Times) (i u : Nat) (hi : i < k+1) (hu : u ≤ g i) :
    linkSV (tailPT k e g) id (ptPT k g i u) (ptPT k g i 0) := by sorry
theorem nextOB (k : Nat) (e g : Times) (p : Fin (k+1) → Fin (k+1))
    (inv : ∀ i, e (p i).val = i.val) (i : Fin (k+1)) :
    linkSV (tailPT k e g) id (ptPT k g i.val 0) (ptPT k g (p i).val 0) := by sorry
theorem edgeOB (k : Nat) (e g : Times) (p : Fin (k+1) → Fin (k+1))
    (ep : ((List.range (k+1)).map e).Perm (List.range (k+1)))
    (inv : ∀ i, e (p i).val = i.val) (z : VtxPT k g) :
    orbitSpl p (valOB (tailPT k e g z)) (valOB z) := by sorry
theorem linkOB (k : Nat) (e g : Times) (p : Fin (k+1) → Fin (k+1))
    (ep : ((List.range (k+1)).map e).Perm (List.range (k+1)))
    (inv : ∀ i, e (p i).val = i.val) (z w : VtxPT k g) :
    linkSV (tailPT k e g) id z w ↔ orbitSpl p (valOB z) (valOB w) := by sorry
theorem nilOB {V E A : Type} (t h : E → V) (u v : A → V) (x y : V) :
    linkSV (endSV t u v []) (endSV h v u []) x y ↔ linkSV t h x y := by sorry
theorem rootsOB (k : Nat) (e g : Times) (free : List (VtxPT k g))
    (c : chartPC k e g [] free) :
    rootsSV (tailPT k e g) id (ptPT k g 0 0::free) := by sorry
theorem layersOB (k : Nat) (e g : Times) (p : Fin (k+1) → Fin (k+1))
    (ep : ((List.range (k+1)).map e).Perm (List.range (k+1)))
    (inv : ∀ i, e (p i).val = i.val) (free : List (VtxPT k g))
    (c : chartPC k e g [] free) : layersLD p (free.length+1) := by sorry
theorem matchOB [NeZero n] (k s : Nat) (a e g : Times) (p : Fin (k+1) → Fin (k+1))
    (ep : ((List.range (k+1)).map e).Perm (List.range (k+1)))
    (inv : ∀ i, e (p i).val = i.val) (x : Nat → Fin n) :
    avdMatch (List.range (k+1)) x (avdEnd x a) s e g ∧ x 0 = 0 ↔
    admissibleSpl (a ∘ Fin.val) s 0 (x ∘ Fin.val,p,g ∘ Fin.val) := by sorry
theorem subsetOB {A : Type} (xs ys : List A) (h : ys ∈ subsSV xs) : ys ⊆ xs := by sorry
theorem compareOB (k : Nat) (e g : Times)
    (ep : ((List.range (k+1)).map e).Perm (List.range (k+1)))
    (ys : List AvdEq) (free0 free : List (VtxPT k g))
    (c0 : chartPC k e g [] free0) (c : chartPC k e g ys free) :
    free.length ≤ free0.length ∧ (free.length = free0.length →
      ∀ z ∈ ys, linkSV (tailPT k e g) id (leftPC k g z) (rightPC k g z)) := by sorry
theorem lengthOB (k : Nat) (e g : Times)
    (ep : ((List.range (k+1)).map e).Perm (List.range (k+1)))
    (ys : List AvdEq) (free0 free : List (VtxPT k g))
    (c0 : chartPC k e g [] free0) (c : chartPC k e g ys free) :
    free.length ≤ free0.length := by sorry
theorem assignmentOB [NeZero n] (k s : Nat) (a e g : Times) (p : Fin (k+1) → Fin (k+1))
    (ep : ((List.range (k+1)).map e).Perm (List.range (k+1)))
    (q : ((List.range (k+1)).map g).sum = s)
    (inv : ∀ i, e (p i).val = i.val)
    (ys : List AvdEq) (free : List (VtxPT k g)) (c : chartPC k e g ys free)
    (test : testPC n k a e g ys) :
    ∃ f : VtxPT k g → Fin n, respects (tailPT k e g) id (weightResT n a (labPT k e g)) f ∧
      f (ptPT k g 0 0) = 0 ∧ (∀ z ∈ ys, f (leftPC k g z) = f (rightPC k g z)) ∧
      admissibleSpl (a ∘ Fin.val) s 0 (readPC k g f ∘ Fin.val,p,g ∘ Fin.val) := by sorry
theorem witnessOB [NeZero n] (k s : Nat) (a e g : Times) (p : Fin (k+1) → Fin (k+1))
    (ep : ((List.range (k+1)).map e).Perm (List.range (k+1)))
    (q : ((List.range (k+1)).map g).sum = s)
    (inv : ∀ i, e (p i).val = i.val)
    (ys : List AvdEq) (free : List (VtxPT k g)) (c : chartPC k e g ys free)
    (test : testPC n k a e g ys) :
    ∃ x : Fin (k+1) → Fin n, admissibleSpl (a ∘ Fin.val) s 0 (x,p,g ∘ Fin.val) := by sorry
theorem contactOB [NeZero n] (k : Nat) (a e g : Times) (p : Fin (k+1) → Fin (k+1))
    (ep : ((List.range (k+1)).map e).Perm (List.range (k+1)))
    (inv : ∀ i, e (p i).val = i.val) (f : VtxPT k g → Fin n)
    (hf : respects (tailPT k e g) id (weightResT n a (labPT k e g)) f)
    (z : AvdEq) (m : z ∈ avdList e g (List.range (k+1)))
    (eq : f (leftPC k g z) = f (rightPC k g z))
    (link : linkSV (tailPT k e g) id (leftPC k g z) (rightPC k g z)) :
    ∃ t, contactSpl (readPC k g f ∘ Fin.val,p,g ∘ Fin.val) t ∧ orbitSpl p t.1 t.2 := by sorry
theorem internalOB [NeZero n] (k s : Nat) (a e g : Times) (p : Fin (k+1) → Fin (k+1))
    (ep : ((List.range (k+1)).map e).Perm (List.range (k+1)))
    (q : ((List.range (k+1)).map g).sum = s)
    (inv : ∀ i, e (p i).val = i.val)
    (ys : List AvdEq) (free0 free : List (VtxPT k g))
    (c0 : chartPC k e g [] free0) (c : chartPC k e g ys free) (test : testPC n k a e g ys)
    (sub : ys ⊆ avdList e g (List.range (k+1))) (ne : ys ≠ []) (len : free.length = free0.length) :
    ∃ (x : Fin (k+1) → Fin n) (t : Fin (k+1) × Fin (k+1)), admissibleSpl (a ∘ Fin.val) s 0 (x,p,g ∘ Fin.val) ∧
      contactSpl (x,p,g ∘ Fin.val) t ∧ orbitSpl p t.1 t.2 := by sorry
end Circle
namespace Circle
variable {k n : Nat} [NeZero n]
theorem empty_chartCL (k s : Nat) (a e g : Times)
    (p : ((List.range (k+1)).map e).Perm (List.range (k+1)))
    (q : ((List.range (k+1)).map g).sum = s)
    (l : List (Nat → Fin n)) (nd : l.Nodup) (all : ∀ x, x ∈ l ↔ domainPos k x)
    (free : List (VtxPT k g)) (c : chartPC k e g [] free) :
    tot l (fun x => markSV
      (avdMatch (List.range (k+1)) x (avdEnd x a) s e g ∧ x 0=0)) =
    markSV (testPC n k a e g []) * (n : Int)^free.length := by sorry
def alignedCL (y : Block × Block) (m : matchingSpl (k+1) n) :=
  (∀ i, avdRead y.1 (m.2.1 i).val = i.val) ∧
    (avdRead y.2 ∘ Fin.val : Fin (k+1) → Nat) = m.2.2
theorem aligned_uniqueCL (k s : Nat) (a : Times) (m : matchingSpl (k+1) n)
    (h : admissibleSpl (a ∘ Fin.val) s 0 m)
    (y z : Block × Block) (hy : y ∈ avdCandidates k s) (hz : z ∈ avdCandidates k s)
    (dy : alignedCL y m) (dz : alignedCL z m) : y=z := by sorry
theorem aligned_existsCL (k s : Nat) (a : Times) (m : matchingSpl (k+1) n)
    (h : admissibleSpl (a ∘ Fin.val) s 0 m) :
    ∃ y ∈ avdCandidates k s, alignedCL y m := by sorry
def extendCL (x : Fin (k+1) → Fin n) (i : Nat) : Fin n :=
  if h : i < k+1 then x ⟨i,h⟩ else 0
theorem extend_specCL (x : Fin (k+1) → Fin n) :
    domainPos k (extendCL x) ∧ extendCL x ∘ Fin.val = x := by sorry
theorem extend_idCL (x : Nat → Fin n) (h : domainPos k x) :
    extendCL (k:=k) (x ∘ Fin.val) = x := by sorry
theorem aligned_countCL (k s : Nat) (a : Times) (y : Block × Block)
    (hy : y ∈ avdCandidates k s)
    (ms : List (matchingSpl (k+1) n)) (h : enumeratesSpl ms (admissibleSpl (a ∘ Fin.val) s 0))
    (free : List (VtxPT k (avdRead y.2)))
    (ch : chartPC k (avdRead y.1) (avdRead y.2) [] free) :
    tot ms (fun m => markSV (alignedCL y m)) =
      markSV (testPC n k a (avdRead y.1) (avdRead y.2) []) * (n : Int)^free.length := by sorry
theorem layer_of_matchCL (k s c : Nat) (a : Times) (m : matchingSpl (k+1) n)
    (h : admissibleSpl (a ∘ Fin.val) s 0 m) :
    tot (avdCandidates k s) (fun y => markSV (alignedCL y m ∧ layersLD m.2.1 c)) =
      markSV (layersLD m.2.1 c) := by sorry
theorem layer_of_candidateCL (k s c : Nat) (a : Times) (y : Block × Block)
    (hy : y ∈ avdCandidates k s)
    (ms : List (matchingSpl (k+1) n)) (h : enumeratesSpl ms (admissibleSpl (a ∘ Fin.val) s 0))
    (free : List (VtxPT k (avdRead y.2)))
    (ch : chartPC k (avdRead y.1) (avdRead y.2) [] free) :
    tot ms (fun m => markSV (alignedCL y m ∧ layersLD m.2.1 c)) =
      (n : Int)^(c-1) *
        markSV (testPC n k a (avdRead y.1) (avdRead y.2) [] ∧ free.length+1=c) := by sorry
theorem interchangeCL {A B : Type} (xs : List A) (ys : List B) (f : A → B → Int) :
    tot xs (fun x => tot ys (f x)) = tot ys (fun y => tot xs (fun x => f x y)) := by sorry
theorem scaleCL {A : Type} (l : List A) (f : A → Int) (d : Int) :
    tot l (fun x => d * f x) = d * tot l f := by sorry
open scoped Classical in
theorem candidate_layerCL (n : Nat) [NeZero n] (k s c : Nat) (a : Times)
    (T : ChartPC k) (hs : s<n) (hc : 1≤c) (cT : validPC k s T) :
    ((avdCandidates k s).filter (fun y =>
      decide (testPC n k a (avdRead y.1) (avdRead y.2) [] ∧ (T y []).length+1=c))).length =
    weightSumLD n s c ((List.range (k+1)).map a) := by sorry
end Circle
namespace Circle
def coeffTP (L : PolyPC) (d : Nat) : Int :=
  tot L (fun t => if t.2 = d then t.1 else 0)
def degreeTP (L : PolyPC) (d : Nat) :=
  coeffTP L d ≠ 0 ∧ ∀ j, d < j → coeffTP L j = 0
theorem degree_uniqueTP (L : PolyPC) (d j : Nat) (a : degreeTP L d) (b : degreeTP L j) :
    d = j := by sorry
theorem zeroTP {A : Type} (xs : List A) (f : A → Int) (h : ∀ x ∈ xs, f x = 0) :
    tot xs f = 0 := by sorry
theorem collectTP (L : PolyPC) (d : Nat)
    (support : ∀ t ∈ L, t.1 ≠ 0 → t.2 ≤ d) (z : Int) :
    valuePC z L = tot (List.range (d+1)) (fun j => coeffTP L j * z^j) := by sorry
theorem nil_sumTP (xs : List AvdEq) (f : List AvdEq → Int)
    (h : ∀ ys ∈ subsSV xs, ys ≠ [] → f ys = 0) :
    tot (subsSV xs) f = f [] := by sorry
variable {n m : Nat} [NeZero n] [NeZero m]
theorem top_termTP (k s p : Nat) (a e g : Times) (hs : s<n)
    (top : ∀ c, feasibleLD n s c ((List.range (k+1)).map a) → c≤p)
    (ep : ((List.range (k+1)).map e).Perm (List.range (k+1)))
    (q : ((List.range (k+1)).map g).sum = s)
    (ys : List AvdEq) (sub : ys ⊆ avdList e g (List.range (k+1)))
    (free0 free : List (VtxPT k g))
    (c0 : chartPC k e g [] free0) (c : chartPC k e g ys free)
    (test : testPC n k a e g ys) :
    free.length+1 ≤ p ∧ (free.length+1 = p → ys = []) := by sorry
theorem supportTP (k s p : Nat) (a : Times) (T : ChartPC k) (hs : s<n) (cT : validPC k s T)
    (top : ∀ c, feasibleLD n s c ((List.range (k+1)).map a) → c≤p) :
    ∀ t ∈ termsPC n k s a T, t.1 ≠ 0 → t.2 ≤ p-1 := by sorry
noncomputable def termTP (n : Nat) [NeZero n] (k d : Nat) (a : Times)
    (T : ChartPC k) (y : Block × Block) (ys : List AvdEq) : Int :=
  if (T y ys).length = d then
    (-1:Int)^ys.length * markSV (testPC n k a (avdRead y.1) (avdRead y.2) ys)
  else 0
theorem collect_termsTP (n : Nat) [NeZero n] (k s d : Nat) (a : Times) (T : ChartPC k) :
    coeffTP (termsPC n k s a T) d =
      tot (avdCandidates k s) (fun y => tot (subsSV (avdForbidden k y)) (termTP n k d a T y)) := by sorry
theorem leading_rowTP (k s p d : Nat) (a : Times) (T : ChartPC k) (hs : s<n)
    (cT : validPC k s T)
    (top : ∀ c, feasibleLD n s c ((List.range (k+1)).map a) → c≤p) (high : p≤d+1)
    (y : Block × Block) (hy : y ∈ avdCandidates k s) :
    tot (subsSV (avdForbidden k y)) (termTP n k d a T y) =
      markSV (testPC n k a (avdRead y.1) (avdRead y.2) [] ∧ (T y []).length+1=d+1) := by sorry
theorem high_coeffTP (k s p d : Nat) (a : Times) (T : ChartPC k) (hs : s<n)
    (cT : validPC k s T)
    (top : ∀ c, feasibleLD n s c ((List.range (k+1)).map a) → c≤p) (high : p≤d+1) :
    coeffTP (termsPC n k s a T) d =
      (weightSumLD n s (d+1) ((List.range (k+1)).map a) : Int) := by sorry
theorem exact_layerTP (k s p : Nat) (a : Times) (T : ChartPC k) (hs : s<n)
    (cT : validPC k s T) (hp : 0<p) (feas : feasibleLD n s p ((List.range (k+1)).map a))
    (top : ∀ c, feasibleLD n s c ((List.range (k+1)).map a) → c≤p) :
    degreeTP (termsPC n k s a T) (p-1) ∧
    coeffTP (termsPC n k s a T) (p-1) =
      (weightSumLD n s p ((List.range (k+1)).map a) : Int) ∧
    0 < coeffTP (termsPC n k s a T) (p-1) := by sorry
theorem degree_exactTP (k s : Nat) (a : Times) (T : ChartPC k) (hs : s<n)
    (cT : validPC k s T) (mass : ((List.range (k+1)).map a).sum=2*n+s)
    (pos : ∀ i < k+1, 0 < a i) :
    ∃ p, 0<p ∧ p-1≤s+1 ∧ feasibleLD n s p ((List.range (k+1)).map a) ∧
      (∀ c, feasibleLD n s c ((List.range (k+1)).map a) → c≤p) ∧
      degreeTP (termsPC n k s a T) (p-1) ∧
      coeffTP (termsPC n k s a T) (p-1) =
        (weightSumLD n s p ((List.range (k+1)).map a) : Int) ∧
      0 < coeffTP (termsPC n k s a T) (p-1) := by sorry
theorem weight_invariantTP (k s c : Nat) (a b : Times) (T : ChartPC k) (cT : validPC k s T)
    (hn : s<n) (hm : s<m) (hc : 0<c) (eq : shortResT (k+1) s n m a b) :
    weightSumLD n s c ((List.range (k+1)).map a) =
      weightSumLD m s c ((List.range (k+1)).map b) := by sorry
theorem feasible_invariantTP (k s c : Nat) (a b : Times)
    (hn : s<n) (hm : s<m) (hc : 0<c) (eq : shortResT (k+1) s n m a b) :
    feasibleLD n s c ((List.range (k+1)).map a) ↔
      feasibleLD m s c ((List.range (k+1)).map b) := by sorry
theorem exact_polynomialTP (n : Nat) [NeZero n] (k s : Nat) (a : Times) (hs : s<n)
    (mass : ((List.range (k+1)).map a).sum=2*n+s) (pos : ∀ i < k+1, 0 < a i) :
    ∃ (P : PolyPC) (p : Nat),
      P.length ≤ factorial (k+1) * ordChoose (s+k) k * 2^((k+1)*k/2 + k*s) ∧
      0<p ∧ p-1≤s+1 ∧ degreeTP P (p-1) ∧ 0 < coeffTP P (p-1) ∧
      (∀ z, valuePC z P = tot (List.range p) (fun j => coeffTP P j * z^j)) ∧
      ∀ (m : Nat) [NeZero m] (b : Times) (x : Nat) (xs : Block),
        s<m → shortResT (k+1) s n m a b → (List.range (k+1)).map b = x::xs →
        (x::xs).sum=2*m+s →
        valuePC m P = placements xs (arc (0 : Fin m) x) ∧
        feasibleLD m s p (x::xs) ∧ (∀ c, feasibleLD m s c (x::xs) → c≤p) ∧
        coeffTP P (p-1) = (weightSumLD m s p (x::xs) : Int) := by sorry
end Circle
