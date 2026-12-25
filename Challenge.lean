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
theorem orbit_reflSpl (p : α → α) (x : α) : orbitSpl p x x := by sorry
theorem orbit_nextSpl (p : α → α) (x : α) : orbitSpl p x (p x) := by sorry
theorem orbit_transSpl {p : α → α} {x y z : α} (a : orbitSpl p x y)
    (b : orbitSpl p y z) : orbitSpl p x z := by sorry
theorem invariantSpl (U : List α) (p : α → α) (perm : (U.map p).Perm U)
    (F : α → Prop) (f : ∀ x, F x → F (p x)) (x : α) (hx : x ∈ U) (h : F (p x)) : F x := by sorry
theorem orbit_symmSpl {U : List α} (all : ∀ x, x ∈ U) {p : α → α}
    (perm : (U.map p).Perm U) {x y : α} (h : orbitSpl p x y) : orbitSpl p y x := by sorry
variable [DecidableEq α]
def swapSpl (i j x : α) := if x=i then j else if x=j then i else x
def spliceSpl (p : α → α) (i j : α) := fun x => swapSpl i j (p x)
theorem swap_involSpl (i j x : α) : swapSpl i j (swapSpl i j x) = x := by sorry
theorem splice_involSpl (p : α → α) (i j : α) :
    spliceSpl (spliceSpl p i j) i j = p := by sorry
omit [DecidableEq α] in
theorem nodup_mapSpl {β : Type} {l : List α} (h : l.Nodup) (p : α → β)
    (f : ∀ x y, p x = p y → x=y) : (l.map p).Nodup := by sorry
omit [DecidableEq α] in
theorem nodup_permSpl {l k : List α} (a : l.Nodup) (b : k.Nodup)
    (m : ∀ z, z ∈ l ↔ z ∈ k) : l.Perm k := by sorry
theorem splice_permSpl {U : List α} (all : ∀ x, x ∈ U) (nd : U.Nodup)
    {p : α → α} (perm : (U.map p).Perm U) (i j : α) :
    (U.map (spliceSpl p i j)).Perm U := by sorry
def shortSpl (p : α → α) (i j x : α) :=
  ∀ F : α → Prop, F j → (∀ z, p z ≠ i → F (p z) → F z) → F x
omit [DecidableEq α] in
theorem short_pathSpl (p : α → α) {i j : α} (h : orbitSpl p i j) : shortSpl p i j i := by sorry
omit [DecidableEq α] in
theorem short_stepSpl (p : α → α) {i j x : α} (u : shortSpl p i j x) (ne : x ≠ j) :
    p x ≠ i ∧ shortSpl p i j (p x) := by sorry
theorem splice_splitSpl (p : α → α) {i j : α} (ne : i ≠ j) (h : orbitSpl p i j) :
    ¬orbitSpl (spliceSpl p i j) i j := by sorry
theorem splice_mergeSpl {U : List α} (all : ∀ x, x ∈ U) {p : α → α}
    (perm : (U.map p).Perm U) {i j : α} (h : ¬orbitSpl p i j) :
    orbitSpl (spliceSpl p i j) i j := by sorry
theorem splice_toggleSpl {U : List α} (all : ∀ x, x ∈ U) {p : α → α}
    (perm : (U.map p).Perm U) {i j : α} (ne : i ≠ j) :
    orbitSpl (spliceSpl p i j) i j ↔ ¬orbitSpl p i j := by sorry
theorem splice_coverSpl (p : α → α) {i j x y : α}
    (h : orbitSpl (spliceSpl p i j) x y) :
    orbitSpl p x y ∨ (orbitSpl p x i ∨ orbitSpl p x j) ∧ (orbitSpl p i y ∨ orbitSpl p j y) := by sorry
theorem splice_preserveSpl {U : List α} (all : ∀ x, x ∈ U) (nd : U.Nodup)
    {p : α → α} (perm : (U.map p).Perm U) {i j : α} (d : ¬orbitSpl p i j)
    {x y : α} (h : orbitSpl p x y) : orbitSpl (spliceSpl p i j) x y := by sorry
theorem splice_classesSpl {U : List α} (all : ∀ x, x ∈ U) (nd : U.Nodup)
    {p : α → α} (perm : (U.map p).Perm U) {i j : α} (d : ¬orbitSpl p i j)
    (x y : α) : orbitSpl (spliceSpl p i j) x y ↔
    orbitSpl p x y ∨ (orbitSpl p x i ∨ orbitSpl p x j) ∧ (orbitSpl p i y ∨ orbitSpl p j y) := by sorry
theorem splice_twoSpl {p : α → α} {i j : α} (ne : i ≠ j)
    (one : ∀ x y, orbitSpl p x y) :
    ¬orbitSpl (spliceSpl p i j) i j ∧
    ∀ x, orbitSpl (spliceSpl p i j) i x ∨ orbitSpl (spliceSpl p i j) j x := by sorry
theorem splice_cutsSpl {U : List α} (all : ∀ x, x ∈ U) (nd : U.Nodup)
    {p : α → α} (perm : (U.map p).Perm U) {i j : α} (ne : i ≠ j)
    (h : orbitSpl p i j) (z : α) :
    ¬orbitSpl (spliceSpl p i j) z (p z) ↔ p z=i ∨ p z=j := by sorry
theorem splice_distinctSpl {U : List α} (all : ∀ x, x ∈ U) (nd : U.Nodup)
    {p : α → α} (perm : (U.map p).Perm U) {i j k l : α}
    (a : i ≠ j) (b : k ≠ l) (h : orbitSpl p i j) (g : orbitSpl p k l)
    (distinct : ¬((i=k ∧ j=l) ∨ (i=l ∧ j=k))) :
    ∃ x y, ¬(orbitSpl (spliceSpl p i j) x y ↔ orbitSpl (spliceSpl p k l) x y) := by sorry
omit [DecidableEq α] in
theorem pair_restSpl {U : List α} (nd : U.Nodup) {i j : α}
    (a : i ∈ U) (b : j ∈ U) (ne : i ≠ j) :
    ∃ l, U.Perm (i::j::l) ∧ i ∉ l ∧ j ∉ l := by sorry
omit [DecidableEq α] in
theorem pair_sumSpl {U : List α} (nd : U.Nodup) {i j : α} (a : i ∈ U) (b : j ∈ U)
    (ne : i ≠ j) (g : α → Nat) :
    g i + g j ≤ sigma U g ∧ ∀ u : α → Nat, g i+g j=u i+u j →
      (∀ z, z≠i → z≠j → u z=g z) → sigma U g=sigma U u := by sorry
variable {n : Nat} [NeZero n]
def switchedSpl (x : α → Fin n) (g : α → Nat) (i j z : α) :=
  if z=i then clk (x i) (x j+Fin.ofNat n (g j))
  else if z=j then clk (x j) (x i+Fin.ofNat n (g i)) else g z
theorem switch_flipSpl (x : α → Fin n) (g : α → Nat) {i j : α} (ne : i ≠ j)
    (lt : g i+g j<n) (meet : meetsPool (x i,g i) (x j,g j)) :
    let u := switchedSpl x g i j
    flipD (x i) (x j) (g i) (g j) (u i) (u j) ∧ switchedSpl x u i j = g := by sorry
theorem switch_matchSpl {U : List α} (all : ∀ x, x ∈ U) (nd : U.Nodup)
    (A : α → Nat) (x : α → Fin n) (g : α → Nat) (p : α → α) (s : Nat) (hs : s<n)
    (perm : (U.map p).Perm U) (sum : sigma U g=s)
    (eq : ∀ z, x z+Fin.ofNat n (A z)=x (p z)+Fin.ofNat n (g (p z)))
    {i j : α} (ne : i ≠ j) (meet : meetsPool (x i,g i) (x j,g j)) :
    let u := switchedSpl x g i j
    let q := spliceSpl p i j
    (U.map q).Perm U ∧ sigma U u=s ∧
    (∀ z, x z+Fin.ofNat n (A z)=x (q z)+Fin.ofNat n (u (q z))) ∧
    meetsPool (x i,u i) (x j,u j) ∧ switchedSpl x u i j=g ∧
    (orbitSpl q i j ↔ ¬orbitSpl p i j) := by sorry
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
theorem marked_switchSpl (A : Fin r → Nat) (s : Nat) (hs : s<n) (anchor : Fin r)
    (z : markedSpl r n) (h : admissibleSpl A s anchor z.1) (c : contactSpl z.1 z.2) :
    admissibleSpl A s anchor (toggleSpl z).1 ∧ contactSpl (toggleSpl z).1 (toggleSpl z).2 ∧
    toggleSpl (toggleSpl z)=z ∧
    (externalSpl (toggleSpl z).1 (toggleSpl z).2 ↔ ¬externalSpl z.1 z.2) := by sorry
def enumeratesSpl {β : Type} (xs : List β) (P : β → Prop) :=
  xs.Nodup ∧ ∀ x, x ∈ xs ↔ P x
omit [NeZero n] [DecidableEq α] in
theorem unique_listSpl (l : List α) : ∃ u, enumeratesSpl u (fun x => x∈l) := by sorry
omit [NeZero n] [DecidableEq α] in
theorem select_listSpl (l : List α) (P : α → Prop) (cover : ∀ x, P x → x∈l) :
    ∃ u, enumeratesSpl u P := by sorry
omit [NeZero n] in
theorem table_listSpl {β : Type} (U : List α) (V : List β) (f : α → β) :
    ∃ l : List (α → β), ∀ g : α → β, (∀ x∈U, g x∈V) →
      (∀ x, x∉U → g x=f x) → g∈l := by sorry
omit [NeZero n] [DecidableEq α] in
theorem product_listSpl {β : Type} (U : List α) (V : List β) :
    ∃ l, enumeratesSpl l (fun z : α × β => z.1 ∈ U ∧ z.2 ∈ V) := by sorry
theorem matches_listSpl (A : Fin r → Nat) (s : Nat) (anchor : Fin r) :
    ∃ ms : List (matchingSpl r n), enumeratesSpl ms (admissibleSpl A s anchor) := by sorry
theorem contacts_listSpl (m : matchingSpl r n) :
    ∃ cs, enumeratesSpl cs (contactSpl m) := by sorry
omit [NeZero n] [DecidableEq α] in
theorem map_localSpl (l : List α) (nd : l.Nodup) (f : α → α)
    (h : ∀ x ∈ l, f (f x)=x) : (l.map f).Nodup := by sorry
omit [NeZero n] [DecidableEq α] in
theorem half_involSpl (l : List α) (nd : l.Nodup) (f : α → α) (b : α → Bool)
    (h : ∀ x∈l, f x∈l ∧ f (f x)=x ∧ b (f x)=(!b x)) :
    l.length=2*(l.filter b).length := by sorry
omit [NeZero n] [DecidableEq α] in
theorem marked_listSpl {β : Type} (l : List α) (P : α → Prop) (g : α → List β)
    (Q : α → β → Prop) (e : enumeratesSpl l P) (h : ∀ x∈l, enumeratesSpl (g x) (Q x)) :
    enumeratesSpl (l.flatMap (fun x => (g x).map (fun y => (x,y))))
      (fun z => P z.1 ∧ Q z.1 z.2) := by sorry
open scoped Classical in
theorem marked_halfSpl (A : Fin r → Nat) (s : Nat) (hs : s<n) (anchor : Fin r)
    (l : List (markedSpl r n))
    (e : enumeratesSpl l (fun z => admissibleSpl A s anchor z.1 ∧ contactSpl z.1 z.2)) :
    l.length=2*(l.filter (fun z => decide (externalSpl z.1 z.2))).length := by sorry
open scoped Classical in
theorem double_countSpl (A : Fin r → Nat) (s : Nat) (hs : s<n) (anchor : Fin r)
    (ms : List (matchingSpl r n)) (cs : matchingSpl r n → List (Fin r × Fin r))
    (e : enumeratesSpl ms (admissibleSpl A s anchor))
    (h : ∀ m ∈ ms, enumeratesSpl (cs m) (contactSpl m)) :
    sigma ms (fun m => (cs m).length) =
      2*sigma ms (fun m => ((cs m).filter (fun t => decide (externalSpl m t))).length) := by sorry
open scoped Classical in
theorem anchored_halfSpl (A : Fin r → Nat) (s : Nat) (hs : s<n) (anchor : Fin r) :
    ∃ ms : List (matchingSpl r n), ∃ cs : matchingSpl r n → List (Fin r × Fin r),
    enumeratesSpl ms (admissibleSpl A s anchor) ∧ (∀ m, enumeratesSpl (cs m) (contactSpl m)) ∧
    sigma ms (fun m => (cs m).length) =
      2*sigma ms (fun m => ((cs m).filter (fun t => decide (externalSpl m t))).length) := by sorry
open scoped Classical in
def feasibleSpl (n : Nat) (A : Fin r → Nat) (s : Nat) (P : Fin r → Prop) :=
  (∃ i, P i) ∧ (∃ j, ¬P j) ∧
  sigma ((List.finRange r).filter (fun z => decide (P z))) A % n +
  sigma ((List.finRange r).filter (fun z => decide (¬P z))) A % n = s
def atMostOneSpl (n : Nat) (A : Fin r → Nat) (s : Nat) :=
  ∀ P Q, feasibleSpl n A s P → feasibleSpl n A s Q →
    ∀ i j, (P i ↔ P j) ↔ (Q i ↔ Q j)
omit [DecidableEq α] in
theorem residue_blockSpl (l : List α) (p : α → α) (perm : (l.map p).Perm l)
    (x : α → Fin n) (A g : α → Nat) (lt : sigma l g<n)
    (eq : ∀ z, x z+Fin.ofNat n (A z)=x (p z)+Fin.ofNat n (g (p z))) :
    sigma l A % n=sigma l g := by sorry
theorem orbit_feasibleSpl (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (x : Fin r → Fin n) (p : Fin r → Fin r) (g : Fin r → Nat) (anchor : Fin r)
    (m : admissibleSpl A s anchor (x,p,g)) (i j : Fin r) (d : ¬orbitSpl p i j) :
    feasibleSpl n A s (orbitSpl p i) := by sorry
theorem stable_orbitSpl {p : Fin r → Fin r} (perm : ((List.finRange r).map p).Perm (List.finRange r))
    (i z : Fin r) : orbitSpl p i z ↔ orbitSpl p i (p z) := by sorry
theorem cut_of_contactSpl (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (x : Fin r → Fin n) (p : Fin r → Fin r) (g : Fin r → Nat) (anchor : Fin r)
    (m : admissibleSpl A s anchor (x,p,g)) (i j : Fin r) (ne : i≠j)
    (meet : meetsPool (x i,g i) (x j,g j)) (same : orbitSpl p i j) :
    ∃ P, feasibleSpl n A s P ∧ ∀ z, (¬(P z ↔ P (p z))) ↔ p z=i ∨ p z=j := by sorry
theorem one_contactSpl (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (x : Fin r → Fin n) (p : Fin r → Fin r) (g : Fin r → Nat) (anchor : Fin r)
    (m : admissibleSpl A s anchor (x,p,g)) (unique : atMostOneSpl n A s)
    (i j : Fin r) (ne : i≠j) (meet : meetsPool (x i,g i) (x j,g j))
    (same : orbitSpl p i j) :
    (∀ z w, orbitSpl p z w) ∧
    ∀ k l, k≠l → meetsPool (x k,g k) (x l,g l) → (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by sorry
theorem meet_reverseSpl (v w : Fin n × Nat) (h : meetsPool v w) : meetsPool w v := by sorry
theorem rerouteSpl (x y : Fin n) (a b c d : Nat) (e : a+b=c+d)
    (t : x+Fin.ofNat n a=y+Fin.ofNat n d) (w : Fin n × Nat)
    (m : meetsPool (x,a) w) : meetsPool (x,c) w ∨ meetsPool (y,d) w := by sorry
theorem unique_pairSpl (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (x : Fin r → Fin n) (p : Fin r → Fin r) (g : Fin r → Nat) (anchor : Fin r)
    (m : admissibleSpl A s anchor (x,p,g)) (unique : atMostOneSpl n A s)
    (i j : Fin r) (ne : i≠j) (meet : meetsPool (x i,g i) (x j,g j))
    (k l : Fin r) (d : k≠l) (t : meetsPool (x k,g k) (x l,g l)) :
    (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by sorry
theorem few_marksSpl (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (anchor : Fin r) (m : matchingSpl r n) (v : admissibleSpl A s anchor m)
    (unique : atMostOneSpl n A s)
    (l : List (Fin r × Fin r)) (e : enumeratesSpl l (contactSpl m)) : l.length ≤ 1 := by sorry
theorem no_split_contactSpl (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (anchor : Fin r) (m : matchingSpl r n) (v : admissibleSpl A s anchor m)
    (t : Fin r × Fin r) (h : contactSpl m t) :
    ∃ P, feasibleSpl n A s P := by sorry
end Circle
namespace Circle
variable {n : Nat} [NeZero n]
def crsBridge (a : Times) (xs : Block) (w g : Walks n) (p q : Fin n) :=
  w.map Prod.snd = xs.map a ∧ w.map Prod.fst = g.map Prod.fst ∧
    p :: ends w = ends g ++ [q]
theorem crs_join (a : Times) (xs ys : Block) (w u g d : Walks n) (p q r : Fin n)
    (h : crsBridge a xs w g p q) (k : crsBridge a ys u d q r) :
    crsBridge a (xs ++ ys) (w ++ u) (g ++ d) p r := by sorry
theorem crs_block (a : Times) (xs : Block) (ne : xs ≠ []) (x : Fin n) (k : Nat) :
    ∃ w d : Walks n, crsBridge a xs w ((x,k)::d) (x+Fin.ofNat n k)
        (x+Fin.ofNat n (sigma xs a)) ∧ span d = 0 := by sorry
def crsSum : List (Fin n) → Fin n
  | [] => 0
  | x::xs => x+crsSum xs
theorem crs_end_sum (w : Walks n) :
    crsSum (ends w) = crsSum (w.map Prod.fst) + Fin.ofNat n (span w) := by sorry
theorem crs_close (a : Times) (xs : Block) (w g : Walks n) (p q : Fin n)
    (h : crsBridge a xs w g p q) (m : sigma xs a = 2*n+span g) : p = q := by sorry
theorem crs_contact_pair (p q : Fin n × Nat) (w : Walks n)
    (s : span (p::w) < n) (i : q ∈ w) (m : meetsPool p q) :
    1 + totalMeet w ≤ totalMeet (p::w) := by sorry
theorem crs_contact_tail (l w : Walks n) : totalMeet w ≤ totalMeet (l ++ w) := by sorry
theorem crs_contact_two (p q u v : Fin n × Nat) (l w : Walks n)
    (s : span (p::(l ++ q::w)) < n) (i : u ∈ q::w) (j : v ∈ w)
    (m : meetsPool p u) (k : meetsPool q v) :
    2 ≤ totalMeet (p::(l ++ q::w)) := by sorry
def crsRaw (n s : Nat) [NeZero n] (a : Times) (xs : Block) :=
  ∃ (ys : Block) (w g : Walks n) (p : Fin n), ys.Perm xs ∧ crsBridge a ys w g p p ∧
    span g = s ∧ 2 ≤ totalMeet g
theorem crs_make (a : Times) (xs ys : Block) (s : Nat)
    (m : sigma xs a = 2*n+s) (ord : ys.Perm xs)
    (w g : Walks n) (p q : Fin n) (b : crsBridge a ys w g p q)
    (sl : span g = s) (me : 2 ≤ totalMeet g) : crsRaw n s a xs := by sorry
theorem crs_residue (k : Nat) : Fin.ofNat n (k%n) = Fin.ofNat n k := by sorry
theorem crs_disjoint (a : Times) (xs A B C : Block) (s : Nat) (hs : s<n)
    (m : sigma xs a = 2*n+s) (ord : (A ++ B ++ C).Perm xs)
    (eA : A≠[]) (eB : B≠[]) (eC : C≠[])
    (hA : sigma A a%n ≤ s) (hB : sigma B a%n ≤ s) : crsRaw n s a xs := by sorry
theorem crs_shift_pair (i j t z : Nat) (e : t=(i+j)%n) (h : z≤t) :
    (Fin.ofNat n i + inv (Fin.ofNat n z)) + Fin.ofNat n j = 0 + Fin.ofNat n (t-z) := by sorry
theorem crs_crossing (a : Times) (xs I J U V : Block) (s : Nat) (hs : s<n)
    (m : sigma xs a = 2*n+s) (ord : (V ++ I ++ J ++ U).Perm xs)
    (eI : I≠[]) (eJ : J≠[]) (eU : U≠[]) (eV : V≠[])
    (hA : (sigma I a + sigma J a)%n ≤ s)
    (hB : (sigma I a + sigma V a)%n ≤ s) : crsRaw n s a xs := by sorry
def crsSplits (n s : Nat) (a : Times) (i : Nat) (xs : Block) :=
  (cuts xs).filter fun p =>
    !p.2.isEmpty && (sigma (i::p.1) a%n + sigma p.2 a%n == s)
theorem crs_cut_pred (xs : Block) (nd : xs.Nodup) (p : Block × Block) :
    p ∈ cuts xs ↔ ∃ P : Nat → Bool,
      p = (xs.filter P,xs.filter fun j => !P j) := by sorry
theorem crs_cuts_unique (xs : Block) (nd : xs.Nodup) : (cuts xs).Nodup := by sorry
theorem crs_split_spec (n s : Nat) (a : Times) (i : Nat) (xs : Block)
    (nd : xs.Nodup) (p : Block × Block) :
    p ∈ crsSplits n s a i xs ↔
      (∃ P : Nat → Bool, p=(xs.filter P,xs.filter fun j => !P j)) ∧
      p.2≠[] ∧ sigma (i::p.1) a%n + sigma p.2 a%n = s := by sorry
theorem crs_split_unique (n s : Nat) (a : Times) (i : Nat) (xs : Block)
    (nd : xs.Nodup) : (crsSplits n s a i xs).Nodup := by sorry
theorem crs_cases (a : Times) (xs I J U V : Block) (s : Nat) (hs : s<n)
    (m : sigma xs a = 2*n+s) (ord : ((I ++ J) ++ (V ++ U)).Perm xs)
    (eI : I≠[]) (eA : V ++ U≠[]) (eB : J ++ U≠[]) (diff : J≠[] ∨ V≠[])
    (hA : (sigma I a + sigma J a)%n + (sigma V a + sigma U a)%n = s)
    (hB : (sigma I a + sigma V a)%n + (sigma J a + sigma U a)%n = s) :
    crsRaw n s a xs := by sorry
theorem crs_raw_splits (a : Times) (i : Nat) (xs : Block) (s : Nat) (hs : s<n)
    (nd : xs.Nodup) (m : sigma (i::xs) a = 2*n+s)
    (many : 2 ≤ (crsSplits n s a i xs).length) : crsRaw n s a (i::xs) := by sorry
theorem crs_offset_symm (p q : Fin n × Nat) (h : p.2+q.2<n) :
    offsetYes p.1 q.1 p.2 q.2 = offsetYes q.1 p.1 q.2 p.2 := by sorry
theorem crs_meet_perm (w v : Walks n) (h : w.Perm v) (s : span w<n) :
    totalMeet w = totalMeet v := by sorry
def crsMove (t : Fin n) (p : Fin n × Nat) := (t+p.1,p.2)
theorem crs_offset_move (t : Fin n) (p q : Fin n × Nat) (h : p.2+q.2<n) :
    offsetYes (crsMove t p).1 (crsMove t q).1 (crsMove t p).2 (crsMove t q).2 =
    offsetYes p.1 q.1 p.2 q.2 := by sorry
theorem crs_meet_move (t : Fin n) (w : Walks n) (s : span w < n) :
    totalMeet (w.map (crsMove t)) = totalMeet w := by sorry
def crsWalk (x : Nat → Fin n) (a : Times) (xs : Block) : Walks n :=
  xs.map fun i => (x i,a i)
def crsEnds (x : Nat → Fin n) (a : Times) (i : Nat) := x i + Fin.ofNat n (a i)
theorem crs_walk_ends (x : Nat → Fin n) (a : Times) (xs : Block) :
    ends (crsWalk x a xs) = xs.map (crsEnds x a) := by sorry
omit [NeZero n] in
theorem crs_walk_span (x : Nat → Fin n) (a : Times) (xs : Block) :
    span (crsWalk x a xs) = sigma xs a := by sorry
theorem crs_assign {α : Type} (d : α) (xs : Block) (v : List α)
    (nd : xs.Nodup) (len : v.length=xs.length) :
    ∃ f : Nat → α, xs.map f=v := by sorry
omit [NeZero n] in
theorem crs_walk_eq (x : Nat → Fin n) (a : Times) (xs : Block) (w : Walks n)
    (l : w.map Prod.fst=xs.map x) (r : w.map Prod.snd=xs.map a) :
    w=crsWalk x a xs := by sorry
def crsCycle (xs : Block) (s : Nat) (a : Times) (x : Nat → Fin n) (g π : Times) :=
  (xs.map π).Perm xs ∧
    (∃ (j : Nat) (ys : Block), (j::ys).Perm xs ∧ (j::ys).map π = ys ++ [j]) ∧
    (∀ i ∈ xs, crsEnds x a i = crsEnds x g (π i)) ∧ sigma xs g = s
theorem crs_read (a : Times) (i : Nat) (xs : Block) (s : Nat) (hs : s<n)
    (nd : (i::xs).Nodup) (raw : crsRaw n s a (i::xs)) :
    ∃ (x : Nat → Fin n) (g π : Times), crsCycle (i::xs) s a x g π ∧
      2 ≤ totalMeet (crsWalk x g (i::xs)) := by sorry
theorem crs_anchor (a : Times) (xs : Block) (s : Nat) (hs : s<n)
    (x : Nat → Fin n) (g π : Times) (r : crsCycle xs s a x g π)
    (h : 2 ≤ totalMeet (crsWalk x g xs)) (i : Nat) :
    ∃ y : Nat → Fin n, y i=0 ∧ crsCycle xs s a y g π ∧
      2 ≤ totalMeet (crsWalk y g xs) := by sorry
theorem crs_ordered_ends (a : Times) (xs ys : Block) (s : Nat)
    (x : Nat → Fin n) (g π : Times) (c : crsCycle xs s a x g π) (o : ys.Perm xs) :
    ends (crsWalk x g (ys.map π)) = ends (crsWalk x a ys) := by sorry
theorem crs_cover (a : Times) (xs : Block) (s : Nat) (hs : s<n)
    (m : sigma xs a = 2*n+s) (x : Nat → Fin n) (g π : Times)
    (c : crsCycle xs s a x g π) : ∀ v, 2 ≤ visits (crsWalk x a xs) v := by sorry
def crsOrdered (a : Times) (x : Nat → Fin n) (r : Fin n) (ys : Block) :=
  ys.Pairwise fun i j =>
    let u := clk r (crsEnds x a i)
    let v := clk r (crsEnds x a j)
    u < v ∨ (u = v ∧ i ≤ j)
theorem crs_sort (a : Times) (xs : Block) (x : Nat → Fin n) (r : Fin n) :
    ∃ ys : Block, ys.Perm xs ∧ crsOrdered a x r ys := by sorry
theorem crs_times (a : Times) (x : Nat → Fin n) (r : Fin n) (ys : Block)
    (o : crsOrdered a x r ys) : orderedD ((ends (crsWalk x a ys)).map (clk r)) := by sorry
def crsStrict (a : Times) (xs ys : Block) (x : Nat → Fin n) (π : Times) (r : Fin n) :=
  let b := clk r ∘ x
  let ts := (ends (crsWalk x a ys)).map (clk r)
  let L := (schedules b xs ts).length
  let k := (rooms b xs 0 ts).sum
  ys.map π ∈ schedules b xs ts ∧ 2 ≤ k ∧ 2*(L-1) < L*k
theorem crs_pool_strict (a : Times) (xs ys : Block) (s : Nat) (hs : s<n)
    (x : Nat → Fin n) (g π : Times) (c : crsCycle xs s a x g π)
    (h : 2 ≤ totalMeet (crsWalk x g xs)) (r : Fin n)
    (cut : ∀ p ∈ crsWalk x g xs, clk r p.1+p.2<n)
    (o : ys.Perm xs) (sort : crsOrdered a x r ys) :
    crsStrict a xs ys x π r := by sorry
theorem crs_two_splits (a : Times) (i : Nat) (xs : Block) (s : Nat) (hs : s<n)
    (nd : (i::xs).Nodup) (m : sigma (i::xs) a = 2*n+s)
    (many : 2 ≤ (crsSplits n s a i xs).length) :
    ∃ (x : Nat → Fin n) (g π : Times), x i=0 ∧ crsCycle (i::xs) s a x g π ∧
      (∀ v, 2 ≤ visits (crsWalk x a (i::xs)) v) ∧
      2 ≤ totalMeet (crsWalk x g (i::xs)) ∧
      ∃ (r : Fin n) (ys : Block), (∀ p ∈ crsWalk x g (i::xs), clk r p.1+p.2<n) ∧
        ys.Perm (i::xs) ∧ crsOrdered a x r ys ∧ crsStrict a (i::xs) ys x π r := by sorry
theorem crs_cuts_empty (xs : Block) :
    (cuts xs).filter (fun p => p.2.isEmpty) = [(xs,[])] := by sorry
theorem crs_flat_single {α β : Type} (l : List α) (p : α → Bool)
    (f : α → β) (g : α → List β) (h : ∀ i, g i = if p i then [f i] else []) :
    l.flatMap g = (l.filter p).map f := by sorry
theorem crs_part_zero (k : Nat) (xs : Block) :
    (partitions k xs).filter (fun b => b.length == 0) =
      if xs.isEmpty then [[]] else [] := by sorry
theorem crs_part_one (k : Nat) (xs : Block) :
    (partitions (k+1) xs).filter (fun b => b.length == 1) =
      if xs.isEmpty then [] else [[xs]] := by sorry
theorem crs_part_two (k i : Nat) (xs : Block) :
    (partitions (k+2) (i::xs)).filter (fun b => b.length == 2) =
      ((cuts xs).filter (fun p => !p.2.isEmpty)).map (fun p => [i::p.1,p.2]) := by sorry
theorem crs_partition_splits (n s : Nat) (a : Times) (i : Nat) (xs : Block) :
    ((partitions (i::xs).length ((i::xs).map a)).filter
      (fun bs => bs.length == 2 && sigma bs (res n) == s)) =
    (crsSplits n s a i xs).map (fun p => [(i::p.1).map a,p.2.map a]) := by sorry
theorem crs_split_count (n s : Nat) (a : Times) (i : Nat) (xs : Block) :
    ((partitions (i::xs).length ((i::xs).map a)).filter
      (fun bs => bs.length == 2 && sigma bs (res n) == s)).length =
      (crsSplits n s a i xs).length := by sorry
def crsMarks {r : Nat} (f : Fin r → Fin n × Nat) :
    List (Fin r) → List (Fin r × Fin r)
  | [] => []
  | i::xs =>
    ((xs.filter (fun j => offsetYes (f i).1 (f j).1 (f i).2 (f j).2 == 1)).map
      (fun j => (i,j))) ++ crsMarks f xs
theorem crs_marks_size {r : Nat} (f : Fin r → Fin n × Nat) (xs : List (Fin r)) :
    (crsMarks f xs).length = totalMeet (xs.map f) := by sorry
theorem crs_marks_sound {r : Nat} (f : Fin r → Fin n × Nat) (xs : List (Fin r))
    (ord : xs.Pairwise (· < ·)) (s : span (xs.map f)<n) (p : Fin r × Fin r)
    (h : p ∈ crsMarks f xs) :
    p.1∈xs ∧ p.2∈xs ∧ p.1<p.2 ∧ meetsPool (f p.1) (f p.2) := by sorry
theorem crs_marks_unique {r : Nat} (f : Fin r → Fin n × Nat) (xs : List (Fin r))
    (ord : xs.Pairwise (· < ·)) (nd : xs.Nodup) (s : span (xs.map f)<n) :
    (crsMarks f xs).Nodup := by sorry
theorem crs_finite_witness {r : Nat} (A : Fin r → Nat) (anchor : Fin r)
    (s : Nat) (hs : s<n) (m : sigma (List.finRange r) A = 2*n+s)
    (many : 2 ≤ ((partitions r ((List.finRange r).map A)).filter
      (fun bs => bs.length == 2 && sigma bs (res n) == s)).length) :
    ∃ (x : Fin r → Fin n) (p : Fin r → Fin r) (g : Fin r → Nat),
      x anchor=0 ∧ ((List.finRange r).map p).Perm (List.finRange r) ∧
      sigma (List.finRange r) g=s ∧
      (∀ z, x z+Fin.ofNat n (A z)=x (p z)+Fin.ofNat n (g (p z))) ∧
      ∃ t u : Fin r × Fin r, t≠u ∧
        (t.1<t.2 ∧ meetsPool (x t.1,g t.1) (x t.2,g t.2)) ∧
        (u.1<u.2 ∧ meetsPool (x u.1,g u.1) (x u.2,g u.2)) := by sorry
theorem crs_marks_complete {r : Nat} (f : Fin r → Fin n × Nat) (xs : List (Fin r))
    (ord : xs.Pairwise (· < ·)) (s : span (xs.map f)<n)
    (i j : Fin r) (hi : i ∈ xs) (hj : j ∈ xs) (lt : i < j)
    (h : meetsPool (f i) (f j)) : (i,j) ∈ crsMarks f xs := by sorry
theorem crs_mark_count {r : Nat} (f : Fin r → Fin n × Nat)
    (s : span ((List.finRange r).map f)<n) (cs : List (Fin r × Fin r))
    (d : cs.Nodup)
    (spec : ∀ t, t ∈ cs ↔ t.1 < t.2 ∧ meetsPool (f t.1) (f t.2)) :
    cs.length = totalMeet ((List.finRange r).map f) := by sorry
end Circle
