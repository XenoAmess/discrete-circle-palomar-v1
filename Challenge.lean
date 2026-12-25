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
theorem filterCutsUspl {α : Type} (l : List α) (A : α → Nat) (p : α → Bool) :
    ((l.filter p).map A, (l.filter (fun z => !(p z))).map A) ∈ cuts (l.map A) := by sorry
theorem feasibleUspl {n r s : Nat} (A : Fin r → Nat) (P : Fin r → Prop)
    (h : feasibleSpl n A s P) : splitSpc n s ((List.finRange r).map A) := by sorry
variable {n r s : Nat} [NeZero n]
theorem disjointUspl (a : Times) (A : Nat → Fin n) (hr : 0 < r) (hs : s < n)
    (no : splitSpc n s ((List.range r).map a) = false) (f g : Times)
    (m : ordLabelled a (List.range r) s f (fun i => (A i,g i))) :
    (∀ i < r, ∀ j < r, orbitSpl f i j) ∧
    ∀ i < r, ∀ j < r, i ≠ j → ¬meetsPool (A i,g i) (A j,g j) := by sorry
def wordsUspl (n : Nat) : Nat → List (List (Fin n))
  | 0 => [[]]
  | k+1 => ordProduct (List.finRange n) (wordsUspl n k) List.cons
theorem words_memUspl (n k : Nat) (x : List (Fin n)) :
    x ∈ wordsUspl n k ↔ x.length=k := by sorry
theorem words_uniqueUspl (n k : Nat) : (wordsUspl n k).Nodup := by sorry
def anchorUspl (n : Nat) [NeZero n] (r : Nat) :=
  (wordsUspl n (r-1)).map (0 :: ·)
theorem anchor_uniqueUspl (n : Nat) [NeZero n] (r : Nat) : (anchorUspl n r).Nodup := by sorry
def siteUspl (x : List (Fin n)) (i : Nat) : Fin n := x[i]?.getD 0
theorem anchor_memUspl (hr : 0<r) (x : List (Fin n)) :
    x ∈ anchorUspl n r ↔ x.length=r ∧ siteUspl x 0 = 0 := by sorry
theorem site_mapUspl (r : Nat) (f : Nat → Fin n) (i : Nat) (hi : i<r) :
    siteUspl ((List.range r).map f) i = f i := by sorry
theorem map_siteUspl (x : List (Fin n)) (l : x.length=r) :
    (List.range r).map (siteUspl x) = x := by sorry
theorem walkUspl (x : List (Fin n)) (a : Block) (l : x.length=r) (u : a.length=r) :
    x.zip a = avdWalk (List.range r) (siteUspl x) (avdRead a) := by sorry
theorem product_totUspl {α β γ : Type} (xs : List α) (ys : List β) (f : α → β → γ)
    (g : γ → Int) :
    tot (ordProduct xs ys f) g = tot xs (fun x => tot ys (fun y => g (f x y))) := by sorry
theorem fullUspl (a : Block) (p : Profile n) :
    placements a p = tot (wordsUspl n a.length)
      (fun x => covered (fun v => p v + visits (x.zip a) v)) := by sorry
theorem tot_congrUspl {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ x ∈ xs, f x = g x) : tot xs f = tot xs g := by sorry
theorem anchoredUspl (a : Nat) (as : Block) (len : (a::as).length = r) :
    placements as (arc (0 : Fin n) a) = tot (anchorUspl n r) (fun x =>
      markSV (∀ v, 2 ≤ visits (avdWalk (List.range r) (siteUspl x) (avdRead (a::as))) v)) := by sorry
theorem swapUspl {α β : Type} (xs : List α) (ys : List β) (f : α → β → Int) :
    tot xs (fun x => tot ys (f x)) = tot ys (fun y => tot xs (fun x => f x y)) := by sorry
theorem countUspl {α β : Type} (xs : List α) (ys : List β) (P : α → Prop) (R : α → β → Prop)
    (nx : xs.Nodup) (ny : ys.Nodup)
    (row : ∀ x ∈ xs, P x ↔ ∃ y ∈ ys, R x y)
    (uniq : ∀ x ∈ xs, ∀ y ∈ ys, ∀ z ∈ ys, R x y → R x z → y=z)
    (col : ∀ y ∈ ys, ∃ x ∈ xs, R x y ∧ ∀ z ∈ xs, R z y → z=x) :
    tot xs (fun x => markSV (P x)) = (ys.length : Int) := by sorry
theorem fin_readUspl {α : Type} (A : Fin r → α) (f : Nat → α)
    (e : (List.range r).map f = (List.finRange r).map A) (i : Fin r) : f i.val=A i := by sorry
theorem fin_walkUspl (A : Fin r → Nat) (x : List (Fin n)) :
    avdWalk (List.range r) (siteUspl x) (avdRead ((List.finRange r).map A)) =
      (List.finRange r).map (fun i => (siteUspl x i.val, A i)) := by sorry
theorem fin_siteUspl (y : Fin r → Fin n) (i : Fin r) :
    siteUspl ((List.finRange r).map y) i.val = y i := by sorry
theorem fin_headUspl (r : Nat) (hr : 0<r) (A : Fin r → Nat) :
    A ⟨0,hr⟩ :: (((List.finRange r).map A).drop 1) = (List.finRange r).map A := by sorry
theorem placementsUspl (r : Nat) (hr : 0<r) (A : Fin r → Nat) (xs : List (Fin r → Fin n))
    (enum : enumeratesSpl xs (fun x => x ⟨0,hr⟩=0 ∧
      ∀ v, 2 ≤ visits ((List.finRange r).map (fun i => (x i,A i))) v)) :
    placements (((List.finRange r).map A).drop 1) (arc (0 : Fin n) (A ⟨0,hr⟩)) =
      (xs.length : Int) := by sorry
def readsUspl (x : List (Fin n)) (cs : List (OrdCycle n)) :=
  ∃ f g : Times, ordReads f (fun i => (siteUspl x i,g i)) cs
theorem rowUspl (a : Times) (hr : 0<r) (hs : s<n)
    (mass : ((List.range r).map a).sum = 2*n+s)
    (x : List (Fin n)) (hx : x ∈ anchorUspl n r) :
    (∀ v, 2 ≤ visits (avdWalk (List.range r) (siteUspl x) a) v) ↔
      ∃ cs ∈ ordMatches n a (List.range r) s, readsUspl x cs := by sorry
theorem uniqueUspl (a : Times) (hr : 0<r) (hs : s<n)
    (mass : ((List.range r).map a).sum = 2*n+s)
    (no : splitSpc n s ((List.range r).map a) = false)
    (x : List (Fin n)) (cs ds : List (OrdCycle n))
    (h : cs ∈ ordMatches n a (List.range r) s) (k : ds ∈ ordMatches n a (List.range r) s)
    (p : readsUspl x cs) (q : readsUspl x ds) : cs=ds := by sorry
theorem columnUspl (a : Times) (hr : 0<r) (hs : s<n) (cs : List (OrdCycle n))
    (h : cs ∈ ordMatches n a (List.range r) s) :
    ∃ x ∈ anchorUspl n r, readsUspl x cs ∧ ∀ y ∈ anchorUspl n r, readsUspl y cs → y=x := by sorry
theorem match_countUspl (a : Times) (hr : 0<r) (hs : s<n)
    (mass : ((List.range r).map a).sum = 2*n+s)
    (no : splitSpc n s ((List.range r).map a) = false) :
    tot (anchorUspl n r) (fun x => markSV
      (∀ v, 2 ≤ visits (avdWalk (List.range r) (siteUspl x) a) v)) =
      ((ordMatches n a (List.range r) s).length : Int) := by sorry
theorem chooseUspl (m k : Nat) : ordChoose m k = chooseSpc m k := by sorry
theorem singleUspl (a : Times) (hr : 0<r) (hs : s<n)
    (mass : ((List.range r).map a).sum = 2*n+s)
    (no : splitSpc n s ((List.range r).map a) = false) :
    (ordMatches n a (List.range r) s).length =
      factorial (r-1) * chooseSpc (s+r-1) (r-1) := by sorry
theorem baselineUspl (n r s : Nat) [NeZero n] (hr : 3 ≤ r) (hs : s<n)
    (a : Nat) (as : Block) (mem : a::as ∈ admSpc n r s)
    (no : splitSpc n s (a::as) = false) :
    placements as (arc (0 : Fin n) a) =
      (↑(factorial (r-1) * chooseSpc (s+r-1) (r-1)) : Int) := by sorry
end Circle
