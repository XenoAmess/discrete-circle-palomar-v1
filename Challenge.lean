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
def chooseSpc : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => chooseSpc n k + chooseSpc n (k+1)
theorem chooseSpc_zero {n k : Nat} (e : n < k) : chooseSpc n k = 0 := by sorry
theorem chooseSpc_self (n : Nat) : chooseSpc n n = 1 := by sorry
theorem chooseSpc_next (n : Nat) : chooseSpc (n+1) n = n+1 := by sorry
def fallSpc (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (n-k) * fallSpc n k
theorem chooseSpc_fall (n k : Nat) : factorial k * chooseSpc n k = fallSpc n k := by sorry
theorem nodupMapSpc {α β : Type} {L : List α} (f : α → β)
    (nd : L.Nodup) (inj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a=b) :
    (L.map f).Nodup := by sorry
theorem subsetSpc {α : Type} {L R : List α} (nd : L.Nodup) (sub : ∀ a ∈ L, a ∈ R) :
    L.length ≤ R.length := by sorry
def addSpc : Nat → Nat → Block → Block
  | _, _, [] => []
  | 0, b, x::xs => (x+b)::xs
  | k+1, b, x::xs => x :: addSpc k b xs
theorem addSpc_inj (k b : Nat) (xs ys : Block) :
    addSpc k b xs = addSpc k b ys → xs=ys := by sorry
def posSpc (xs : Block) := ∀ a ∈ xs, 0 < a
def compsSpc : Nat → Nat → List Block
  | 0, 0 => [[]]
  | 0, _+1 => []
  | _+1, 0 => []
  | r+1, t+1 => (compsSpc r t).map (1 :: ·) ++
      (compsSpc (r+1) t).map (addSpc 0 1)
theorem mem_compsSpc (r t : Nat) (xs : Block) :
    xs ∈ compsSpc r t ↔ xs.length = r ∧ xs.sum = t ∧ posSpc xs := by sorry
theorem nodup_compsSpc (r t : Nat) : (compsSpc r t).Nodup := by sorry
theorem count_compsSpc (r t : Nat) (h : 0<r) (ht : 0<t) :
    (compsSpc r t).length = chooseSpc (t-1) (r-1) := by sorry
def weakSpc (r t : Nat) := (compsSpc r (t+r)).map (List.map Nat.pred)
theorem shiftSumSpc (xs : Block) (b : Nat) :
    (xs.map (· + b)).sum = xs.sum + xs.length*b := by sorry
theorem shiftPosSpc (xs : Block) (h : posSpc xs) :
    (xs.map Nat.pred).map (· + 1) = xs := by sorry
theorem mem_weakSpc (r t : Nat) (xs : Block) :
    xs ∈ weakSpc r t ↔ xs.length = r ∧ xs.sum = t := by sorry
theorem nodup_weakSpc (r t : Nat) : (weakSpc r t).Nodup := by sorry
theorem count_weakSpc (r t : Nat) (h : 0 < r) :
    (weakSpc r t).length = chooseSpc (t+r-1) (r-1) := by sorry
def capSpc (n : Nat) : Nat → Block → Bool
  | 0, _ => true
  | _+1, [] => true
  | k+1, x::xs => decide (x < n) && capSpc n k xs
def boundedSpc (n k r t : Nat) := (compsSpc r t).filter (capSpc n k)
def admSpc (n r s : Nat) := boundedSpc n r r (2*n+s)
theorem capSpc_all (n : Nat) (xs : Block) :
    capSpc n xs.length xs ↔ ∀ x ∈ xs, x < n := by sorry
theorem admSpc_iff (n r s : Nat) (xs : Block) :
    xs ∈ admSpc n r s ↔ xs.length = r ∧ xs.sum = 2*n+s ∧
      ∀ a ∈ xs, 0 < a ∧ a < n := by sorry
theorem boundedSpc_nodup (n k r t : Nat) : (boundedSpc n k r t).Nodup := by sorry
theorem capSpc_push (n k : Nat) (xs : Block) (h : k < xs.length)
    (p : posSpc xs) (c : capSpc n k xs) :
    (addSpc k (n-1) xs).length = xs.length ∧
    (addSpc k (n-1) xs).sum = xs.sum + (n-1) ∧
    posSpc (addSpc k (n-1) xs) ∧
    capSpc n k (addSpc k (n-1) xs) ∧ ¬capSpc n (k+1) (addSpc k (n-1) xs) := by sorry
theorem capSpc_pull (n k : Nat) (xs : Block) (p : posSpc xs) (c : capSpc n k xs) :
    capSpc n (k+1) xs ∨
    ∃ ys, ys.length = xs.length ∧ ys.sum + (n-1) = xs.sum ∧ posSpc ys ∧
      capSpc n k ys ∧ addSpc k (n-1) ys = xs := by sorry
theorem capSpc_down (n k : Nat) (xs : Block) (e : capSpc n (k+1) xs) :
    capSpc n k xs := by sorry
theorem boundedSpc_step (n k r t : Nat) (h : k<r) :
    (boundedSpc n (k+1) r (t+(n-1))).length + (boundedSpc n k r t).length =
      (boundedSpc n k r (t+(n-1))).length := by sorry
theorem capSpc_early (n k : Nat) (xs : Block) (p : posSpc xs)
    (h : xs.sum+1 < n + xs.length) : capSpc n k xs := by sorry
theorem boundedSpc_base (n k r t : Nat) (hr : 0<r) (ht : 0<t)
    (h : k=0 ∨ t+1<n+r) :
    (boundedSpc n k r t).length = chooseSpc (t-1) (r-1) := by sorry
theorem chooseSpc_one (k : Nat) : chooseSpc k 1 = k := by sorry
theorem boundedSpc_low (n k r s : Nat) (h : k ≤ r) (hr : 3 ≤ r) (hs : s<n) :
    (boundedSpc n k r (n+s+1)).length + k*chooseSpc (s+1) (r-1) =
      chooseSpc (n+s) (r-1) := by sorry
theorem boundedSpc_high (n k r s : Nat) (h : k ≤ r) (hr : 3 ≤ r) (hs : s<n) :
    (boundedSpc n k r (2*n+s)).length + k*chooseSpc (n+s) (r-1) =
      chooseSpc (2*n+s-1) (r-1) + chooseSpc k 2 * chooseSpc (s+1) (r-1) := by sorry
theorem count_admSpc (n r s : Nat) (hr : 3 ≤ r) (hs : s<n) :
    (admSpc n r s).length + r*chooseSpc (n+s) (r-1) =
      chooseSpc (2*n+s-1) (r-1) + chooseSpc r 2 * chooseSpc (s+1) (r-1) := by sorry
def masksSpc := allMasks
def weaveSpc : List Bool → Block → Block → Block
  | true::l, x::xs, ys => x::weaveSpc l xs ys
  | false::l, xs, y::ys => y::weaveSpc l xs ys
  | _, _, _ => []
theorem mask_weaveSpc (a : Block) (m : List Bool) (h : m.length=a.length) :
    m.count true = (splitMask a m).1.length ∧
    weaveSpc m (splitMask a m).1 (splitMask a m).2 = a := by sorry
theorem mask_cutsSpc (a x y : Block) (p : (x,y) ∈ cuts a) :
    ∃ m ∈ masksSpc a.length, m.count true = x.length ∧ weaveSpc m x y = a := by sorry
theorem masks_lengthSpc (r : Nat) : (masksSpc r).length = 2^r := by sorry
theorem flat_sizeSpc {α β : Type} (l : List α) (f : α → List β) (m : Nat)
    (h : ∀ x ∈ l, (f x).length = m) :
    (l.flatMap f).length = l.length * m := by sorry
def wordsSpc (n : Nat) : Nat → List Block
  | 0 => [[]]
  | k+1 => (List.range n).flatMap fun x => (wordsSpc n k).map (x :: ·)
theorem words_lengthSpc (n k : Nat) : (wordsSpc n k).length = n^k := by sorry
theorem words_memSpc (n k : Nat) (xs : Block) :
    xs ∈ wordsSpc n k ↔ xs.length = k ∧ ∀ x ∈ xs, x < n := by sorry
def sumsSpc (n s : Nat) : Block :=
  (List.range 3).flatMap fun j => (List.range (s+1)).map (fun b => j*n+b)
theorem sums_countSpc (n s : Nat) : (sumsSpc n s).length = 3*(s+1) := by sorry
theorem sums_coverSpc (n s t : Nat) (hs : s<n) (u : t ≤ 2*n+s) (p : t%n ≤ s) :
    t ∈ sumsSpc n s := by sorry
def decodeSpc (n s : Nat) (m : List Bool) (t : Nat) (w : Block) : Block :=
  let u := w.take (m.count true - 1)
  let v := w.drop (m.count true - 1)
  weaveSpc m ((t-u.sum)::u) ((2*n+s-t-v.sum)::v)
def overSpc (n r s : Nat) :=
  (masksSpc r).flatMap fun m =>
    (sumsSpc n s).flatMap fun t => (wordsSpc n (r-2)).map (decodeSpc n s m t)
theorem over_countSpc (n r s : Nat) :
    (overSpc n r s).length = 2^r * (3*(s+1)) * n^(r-2) := by sorry
theorem cuts_memSpc (a x y : Block) (p : (x,y) ∈ cuts a) (z : Nat) (h : z ∈ x ∨ z ∈ y) :
    z ∈ a := by sorry
def splitSpc (n s : Nat) (a : Block) : Bool :=
  (cuts a).any fun p => !p.1.isEmpty && !p.2.isEmpty && decide (res n p.1 ≤ s)
theorem split_iffSpc (n s : Nat) (a : Block) :
    splitSpc n s a ↔ ∃ x y, (x,y) ∈ cuts a ∧ x ≠ [] ∧ y ≠ [] ∧ x.sum % n ≤ s := by sorry
theorem cut_decodeSpc (n r s : Nat) (a x y : Block) (b : List Bool)
    (p : a ∈ admSpc n r s) (m : (x,y) ∈ cuts a) (u : x ≠ []) (v : y ≠ [])
    (c : b.count true = x.length) (w : weaveSpc b x y = a) :
    a ∈ (wordsSpc n (r-2)).map (decodeSpc n s b x.sum) := by sorry
theorem fixed_boundSpc (n r s t : Nat) (b : List Bool) (l : b.length=r) :
    ((admSpc n r s).filter (fun a =>
      let p := splitMask a b
      !p.1.isEmpty && !p.2.isEmpty && (p.1.sum == t))).length ≤ n^(r-2) := by sorry
theorem over_allSpc (n r s : Nat) (hs : s<n) (a : Block)
    (p : a ∈ admSpc n r s) (h : splitSpc n s a) : a ∈ overSpc n r s := by sorry
theorem split_boundSpc (n r s : Nat) (hs : s<n) :
    ((admSpc n r s).filter (splitSpc n s)).length ≤ 2^r * (3*(s+1)) * n^(r-2) := by sorry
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
theorem legs_lowerSpc (n s x : Nat) (ys : Block) (h : legsSpc n s x ys) :
    x+s<n ∧ ∀ y ∈ ys, x+s<y := by sorry
theorem legs_orderSpc (n s x : Nat) (ys : Block) :
    legsSpc n s x ys ↔ (∀ y ∈ x::ys, y+s<n) ∧
      (x::ys).Pairwise (fun u v => u+s<v) := by sorry
theorem legs_buildSpc (n s x : Nat) (ys : Block) (h : legsSpc n s x ys) :
    (distSpc n s x ys).length = ys.length+1 ∧ posSpc (distSpc n s x ys) ∧
    x+(ys.length+1)*s+(distSpc n s x ys).sum=n ∧ sitesSpc s x (distSpc n s x ys)=ys := by sorry
theorem legs_distSpc (n s x : Nat) (as : Block) (p : posSpc as)
    (q : as ≠ []) (e : x+as.length*s+as.sum=n) :
    (sitesSpc s x as).length+1 = as.length ∧ legsSpc n s x (sitesSpc s x as) ∧
      distSpc n s x (sitesSpc s x as)=as := by sorry
def rowsSpc (n r s : Nat) := (compsSpc r (n-r*s)).map (sitesSpc s 0)
theorem gap_dataSpc (n r s : Nat) (hr : 0<r) (a : Block) (h : a ∈ compsSpc r (n-r*s)) :
    (sitesSpc s 0 a).length+1=r ∧ legsSpc n s 0 (sitesSpc s 0 a) ∧
      distSpc n s 0 (sitesSpc s 0 a)=a := by sorry
theorem rows_nodupSpc (n r s : Nat) (hr : 0<r) : (rowsSpc n r s).Nodup := by sorry
theorem rows_memSpc (n r s : Nat) (hr : 0<r) (ys : Block) :
    ys ∈ rowsSpc n r s ↔ ys.length+1=r ∧ legsSpc n s 0 ys := by sorry
theorem rows_countSpc (n r s : Nat) (hr : 2 ≤ r) :
    (rowsSpc n r s).length = chooseSpc (n-r*s-1) (r-1) := by sorry
theorem nodupFlatSpc {α β : Type} (l : List α) (f : α → List β) (q : l.Nodup)
    (nd : ∀ x ∈ l, (f x).Nodup)
    (dis : ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ f x, z ∈ f y → x=y) : (l.flatMap f).Nodup := by sorry
def anchorSpc (n r : Nat) := (wordsSpc n (r-1)).map (0 :: ·)
theorem nodup_wordsSpc (n k : Nat) : (wordsSpc n k).Nodup := by sorry
theorem nodup_anchorSpc (n r : Nat) : (anchorSpc n r).Nodup := by sorry
theorem count_anchorSpc (n r : Nat) : (anchorSpc n r).length = n^(r-1) := by sorry
def shuffleSpc (ys : Block) :=
  (schedules (fun _ => 0) ys (List.replicate ys.length 0)).map (0 :: ·)
theorem shuffle_memSpc (a ys : Block) :
    a ∈ shuffleSpc ys ↔ ∃ xs, a=0::xs ∧ xs.Perm ys := by sorry
theorem shuffle_sizeSpc (ys : Block) : (shuffleSpc ys).length = factorial ys.length := by sorry
def startsSpc (n r s : Nat) := (rowsSpc n r s).flatMap shuffleSpc
theorem mem_startsSpc (n r s : Nat) (a : Block) (hr : 0<r) :
    a ∈ startsSpc n r s ↔ ∃ u v : Block, a=0::u ∧ u.Perm v ∧ (0::v).length=r ∧
      (∀ x ∈ 0::v, x+s<n) ∧ (0::v).Pairwise (fun x y => x+s<y) := by sorry
theorem subset_startsSpc (n r s : Nat) (hr : 0<r) : startsSpc n r s ⊆ anchorSpc n r := by sorry
theorem nodup_startsSpc (n r s : Nat) (hr : 0<r) : (startsSpc n r s).Nodup := by sorry
theorem count_startsSpc (n r s : Nat) (hr : 2 ≤ r) :
    (startsSpc n r s).length = factorial (r-1) * chooseSpc (n-r*s-1) (r-1) := by sorry
theorem empty_startsSpc (n r s : Nat) (hr : 2 ≤ r) (e : n<r*(s+1)) :
    startsSpc n r s = [] := by sorry
theorem split_resSpc (n s u v : Nat) (hs : s<n) (e : u+v=2*n+s) :
    u%n ≤ s ↔ u%n + v%n = s := by sorry
theorem flip_cutSpc (a u v : Block) (h : (u,v) ∈ cuts a) : (v,u) ∈ cuts a := by sorry
theorem unit_cutSpc (a : Block) :
    (cuts a).filter (fun p => p.2.isEmpty) = [(a,[])] := by sorry
theorem unit_partSpc (k : Nat) (a : Block) (h : a ≠ []) : [a] ∈ partitions (k+1) a := by sorry
theorem split_existsSpc (n s : Nat) (a : Block) (hs : s<n) (mass : a.sum=2*n+s) :
    splitSpc n s a ↔ ∃ bs ∈ partitions a.length a, bs.length=2 ∧ sigma bs (res n)=s := by sorry
theorem nosplit_filterSpc (n s : Nat) (a : Block) (hs : s<n)
    (mass : a.sum=2*n+s) (h : splitSpc n s a = false) :
    (partitions a.length a).filter (fun bs => sigma bs (res n) == s) = [[a]] := by sorry
theorem nosplit_sumSpc (n s : Nat) (a : Block) (w : Block → Nat) (hs : s<n)
    (mass : a.sum=2*n+s) (h : splitSpc n s a = false) :
    sumPairs (partitions a.length a) (unscaled n w s) = (w a,0) := by sorry
end Circle
namespace Circle
def permDrp (n : Nat) (p : Times) : Prop :=
  (∀ i, n ≤ i → p i = i) ∧ (∀ i j, p i = p j → i = j) ∧ (∀ j, ∃ i, p i = j)
def swapDrp (n i j : Nat) := if j = n then i else if j = i then n else j
def insDrp (n : Nat) (p : Times) (i : Nat) : Times := fun j => p (swapDrp n i j)
def permsDrp : Nat → List Times
  | 0 => [id]
  | n+1 => (permsDrp n).flatMap fun p => (List.range (n+1)).map (insDrp n p)
def dropsDrp (n : Nat) (p : Times) := sigma (List.range n) (fun i => if p i < i then 1 else 0)
def fixDrp (n : Nat) (p : Times) := sigma (List.range n) (fun i => if p i = i then 1 else 0)
def sumDrp (C : Nat → Nat → Nat) (r s : Nat) := sigma (permsDrp r) (fun p =>
  if dropsDrp r p = 2 ∧ fixDrp r p ≤ s then C (s-fixDrp r p+r-1) (r-1) else 0)
theorem rangeDrp {n : Nat} {p : Times} (h : permDrp n p) (i : Nat) :
    p i < n ↔ i < n := by sorry
theorem swap_twiceDrp (n i j : Nat) : swapDrp n i (swapDrp n i j) = j := by sorry
theorem swap_bijDrp {m n : Nat} {p : Times} (h : permDrp m p) (i : Nat) :
    (∀ a b, insDrp n p i a = insDrp n p i b → a = b) ∧
    (∀ j, ∃ k, insDrp n p i k = j) := by sorry
theorem ins_permDrp {n : Nat} {p : Times} (h : permDrp n p) (i : Nat) (hi : i ≤ n) :
    permDrp (n+1) (insDrp n p i) := by sorry
theorem perms_iffDrp (n : Nat) (p : Times) : p ∈ permsDrp n ↔ permDrp n p := by sorry
theorem listDrp {n : Nat} {p : Times} (h : permDrp n p) :
    ((List.range n).map p).Perm (List.range n) := by sorry
theorem ins_injDrp {n i j : Nat} {p q : Times} (h : permDrp n p) (g : permDrp n q)
    (e : insDrp n p i = insDrp n q j) : p = q ∧ i = j := by sorry
theorem nodupDrp (n : Nat) : (permsDrp n).Nodup := by sorry
theorem lengthDrp (n : Nat) : (permsDrp n).length = factorial n := by sorry
theorem addDrp {α : Type} (l : List α) (f g : α → Nat) :
    sigma l (fun i => f i + g i) = sigma l f + sigma l g := by sorry
theorem constDrp {α : Type} (l : List α) (a : Nat) :
    sigma l (fun _ => a) = a * l.length := by sorry
theorem perm_weightDrp {α : Type} {l k : List α} (h : l.Perm k) (f : α → Nat) :
    sigma l f = sigma k f := by sorry
theorem congDrp {α : Type} (l : List α) (f g : α → Nat) (h : ∀ i ∈ l, f i = g i) :
    sigma l f = sigma l g := by sorry
theorem commuteDrp {α β : Type} (l : List α) (k : List β) (f : α → β → Nat) :
    sigma l (fun x => sigma k (f x)) = sigma k (fun y => sigma l (fun x => f x y)) := by sorry
theorem lastDrp (n : Nat) (f : Times) :
    sigma (List.range (n+1)) f = sigma (List.range n) f + f n := by sorry
theorem pointDrp (n i : Nat) (h : i<n) (a : Nat) :
    sigma (List.range n) (fun j => if j=i then a else 0) = a := by sorry
theorem exceptDrp (n i : Nat) (h : i<n) (f g : Times)
    (e : ∀ j, j<n → j ≠ i → f j = g j) :
    sigma (List.range n) f + g i = sigma (List.range n) g + f i := by sorry
theorem ins_statsDrp {n : Nat} {p : Times} (h : permDrp n p) (i : Nat) (hi : i<n) :
    dropsDrp (n+1) (insDrp n p i) + (if p i < i then 1 else 0) = dropsDrp n p + 1 ∧
    fixDrp (n+1) (insDrp n p i) + (if p i = i then 1 else 0) = fixDrp n p := by sorry
theorem end_statsDrp {n : Nat} {p : Times} (h : permDrp n p) :
    dropsDrp (n+1) (insDrp n p n) = dropsDrp n p ∧
    fixDrp (n+1) (insDrp n p n) = fixDrp n p + 1 := by sorry
def skipDrp (a j : Nat) := if j<a then j else j+1
def backDrp (a j : Nat) := if j<a then j else j-1
def liftDrp (a : Nat) (p : Times) : Times := fun j =>
  if j = a then a else skipDrp a (p (backDrp a j))
def eraseDrp (a : Nat) (p : Times) : Times := fun j => backDrp a (p (skipDrp a j))
theorem skip_neDrp (a j : Nat) : skipDrp a j ≠ a := by sorry
theorem back_skipDrp (a j : Nat) : backDrp a (skipDrp a j) = j := by sorry
theorem skip_backDrp {a j : Nat} (h : j ≠ a) : skipDrp a (backDrp a j) = j := by sorry
theorem skip_eqDrp (a i j : Nat) : skipDrp a i = skipDrp a j ↔ i = j := by sorry
theorem skip_ltDrp (a i j : Nat) : skipDrp a i < skipDrp a j ↔ i < j := by sorry
theorem skip_casesDrp (a j : Nat) : j = a ∨ ∃ i, j = skipDrp a i := by sorry
theorem lift_skipDrp (a : Nat) (p : Times) (j : Nat) :
    liftDrp a p (skipDrp a j) = skipDrp a (p j) := by sorry
theorem lift_permDrp {n : Nat} {p : Times} (h : permDrp n p) (a : Nat) (ha : a ≤ n) :
    permDrp (n+1) (liftDrp a p) := by sorry
theorem erase_liftDrp (a : Nat) (p : Times) : eraseDrp a (liftDrp a p) = p := by sorry
theorem lift_eraseDrp {n : Nat} {p : Times} (h : permDrp (n+1) p)
    (a : Nat) (ha : a ≤ n) (e : p a = a) :
    liftDrp a (eraseDrp a p) = p ∧ permDrp n (eraseDrp a p) := by sorry
theorem skip_rangeDrp (n a : Nat) (ha : a ≤ n) :
    (a :: (List.range n).map (skipDrp a)).Perm (List.range (n+1)) := by sorry
theorem lift_statsDrp (n a : Nat) (ha : a ≤ n) (p : Times) :
    dropsDrp (n+1) (liftDrp a p) = dropsDrp n p ∧
    fixDrp (n+1) (liftDrp a p) = fixDrp n p + 1 := by sorry
theorem erase_statsDrp {n : Nat} {p : Times} (h : permDrp (n+1) p)
    (a : Nat) (ha : a ≤ n) (e : p a = a) :
    dropsDrp n (eraseDrp a p) = dropsDrp (n+1) p ∧
    fixDrp n (eraseDrp a p) + 1 = fixDrp (n+1) p := by sorry
def hitsDrp (n d f : Nat) (p : Times) :=
  if dropsDrp n p = d ∧ fixDrp n p = f then 1 else 0
def numDrp (n d f : Nat) := sigma (permsDrp n) (hitsDrp n d f)
def derDrp (n d : Nat) := numDrp n d 0
theorem filteredDrp {α : Type} (l : List α) (q : α → Bool) (f : α → Nat) :
    sigma (l.filter q) f = sigma l (fun x => if q x then f x else 0) := by sorry
theorem fixed_listDrp (n a : Nat) (ha : a ≤ n) :
    ((permsDrp n).map (liftDrp a)).Perm
      ((permsDrp (n+1)).filter (fun p => decide (p a = a))) := by sorry
theorem specifiedDrp (n a : Nat) (ha : a ≤ n) (d f : Nat) :
    sigma (permsDrp (n+1)) (fun p => if p a = a then hitsDrp (n+1) d (f+1) p else 0) =
      numDrp n d f := by sorry
theorem fixed_countDrp (n d f : Nat) :
    (f+1) * numDrp (n+1) d (f+1) = (n+1) * numDrp n d f := by sorry
theorem one_fixedDrp (n d : Nat) :
    numDrp (n+1) d 1 = (n+1) * derDrp n d := by sorry
theorem sigma_expandDrp (n : Nat) (f : Times → Nat) :
    sigma (permsDrp (n+1)) f = sigma (permsDrp n)
      (fun p => sigma (List.range (n+1)) (fun i => f (insDrp n p i))) := by sorry
theorem der_rowDrp {n : Nat} {p : Times} (h : permDrp n p) (k : Nat) :
    sigma (List.range (n+1)) (fun i => hitsDrp (n+1) (k+1) 0 (insDrp n p i)) =
      (k+1) * hitsDrp n (k+1) 0 p + (n-k) * hitsDrp n k 0 p + hitsDrp n k 1 p := by sorry
theorem der_recDrp (n k : Nat) :
    derDrp (n+1) (k+1) = (k+1) * derDrp n (k+1) + (n-k) * derDrp n k + numDrp n k 1 := by sorry
theorem der_zeroDrp (n : Nat) : derDrp (n+1) 0 = 0 := by sorry
theorem der_oneDrp (n : Nat) (h : 2 ≤ n) : derDrp n 1 = 1 := by sorry
theorem der_two_stepDrp (n : Nat) (h : 3 ≤ n) :
    derDrp (n+1) 2 = 2 * derDrp n 2 + (n-1) + n := by sorry
def HDrp (n : Nat) := 2^(n-1) - n
theorem der_two_exactDrp (n : Nat) (h : 3 ≤ n) :
    derDrp n 2 + 2*n + 1 = 2^n := by sorry
theorem H_exactDrp (n : Nat) (h : 3 ≤ n) : HDrp n + n = 2^(n-1) ∧ 1 ≤ HDrp n := by sorry
theorem der_twoDrp (n : Nat) (h : 3 ≤ n) : derDrp n 2 = 2*HDrp n-1 := by sorry
theorem sum_one_partsDrp (n : Nat) :
    sumDrp chooseSpc (n+1) 1 = (n+1) * derDrp (n+1) 2 + numDrp (n+1) 2 1 := by sorry
theorem H_stepDrp (n : Nat) (h : 3 ≤ n) :
    HDrp (n+1) = 2*HDrp n + n-1 := by sorry
theorem sum_oneDrp (r : Nat) (h : 4 ≤ r) :
    sumDrp chooseSpc r 1 = r * (2*HDrp r-1) + r * (2*HDrp (r-1)-1) ∧
    sumDrp chooseSpc r 1 = r * (3*HDrp r-r) := by sorry
theorem monotoneDrp {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ i ∈ l, f i ≤ g i) : sigma l f ≤ sigma l g := by sorry
theorem sum_lowerDrp (C : Nat → Nat → Nat) (r s : Nat) (h : 3 ≤ r) :
    C (s+r-1) (r-1) ≤ sumDrp C r s := by sorry
theorem four_halfDrp :
    sumDrp chooseSpc 4 1 = 2 * (HDrp 4 * chooseSpc (1+4-1) (4-1)) := by sorry
theorem choose_monoDrp (n m k : Nat) (h : n ≤ m) : chooseSpc n k ≤ chooseSpc m k := by sorry
theorem sum_upperDrp (r s : Nat) :
    sumDrp chooseSpc r s ≤ factorial r * chooseSpc (s+r-1) (r-1) := by sorry
theorem sum_boundsDrp (r s : Nat) (h : 3 ≤ r) :
    chooseSpc (s+r-1) (r-1) ≤ sumDrp chooseSpc r s ∧
    sumDrp chooseSpc r s ≤ factorial r * chooseSpc (s+r-1) (r-1) := by sorry
theorem sum_ratioDrp (r : Nat) (h : 4 ≤ r) :
    sumDrp chooseSpc r 1 + r * chooseSpc (1+r-1) (r-1) =
    3 * HDrp r * chooseSpc (1+r-1) (r-1) := by sorry
def stableDrp (n : Nat) (p c : Times) := ∀ i, i < n → c (p i) = c i
def sameDrp (n : Nat) (p : Times) (i j : Nat) := ∀ c, stableDrp n p c → c i = c j
def singleDrp (n : Nat) (p : Times) := ∀ i, i < n → ∀ j, j < n → sameDrp n p i j
noncomputable def markDrp (n : Nat) (p : Times) : Nat :=
  @ite Nat (singleDrp n p) (Classical.propDecidable _) 1 0
noncomputable def cycDrp (n d : Nat) :=
  sigma (permsDrp n) (fun p => markDrp n p * hitsDrp n d 0 p)
theorem single_insertDrp {n : Nat} {p : Times} (h : permDrp n p) (i : Nat) (hi : i<n) :
    singleDrp (n+1) (insDrp n p i) ↔ singleDrp n p := by sorry
theorem single_nofixDrp {n : Nat} {p : Times} (h : permDrp n p) (hn : 2 ≤ n)
    (q : singleDrp n p) : fixDrp n p = 0 := by sorry
theorem cycle_rowDrp {n : Nat} {p : Times} (h : permDrp n p) (hn : 2 ≤ n) (k : Nat) :
    sigma (List.range (n+1)) (fun i =>
      markDrp (n+1) (insDrp n p i) * hitsDrp (n+1) (k+1) 0 (insDrp n p i)) =
    (k+1)*(markDrp n p * hitsDrp n (k+1) 0 p) + (n-k)*(markDrp n p * hitsDrp n k 0 p) := by sorry
theorem cyc_recDrp (n k : Nat) (hn : 2 ≤ n) :
    cycDrp (n+1) (k+1) = (k+1)*cycDrp n (k+1) + (n-k)*cycDrp n k := by sorry
theorem cyc_zeroDrp (n : Nat) (hn : 1 ≤ n) : cycDrp n 0 = 0 := by sorry
theorem cyc_one_baseDrp : cycDrp 2 1 = 1 := by sorry
theorem cyc_oneDrp (n : Nat) (h : 2 ≤ n) : cycDrp n 1 = 1 := by sorry
theorem cyc_twoDrp (n : Nat) (h : 2 ≤ n) : cycDrp n 2 + n = 2^(n-1) := by sorry
def sourcesDrp (n : Nat) (p : Times) := (List.range n).filter (fun i => decide (p i < i))
theorem sources_lengthDrp (n : Nat) (p : Times) : (sourcesDrp n p).length = dropsDrp n p := by sorry
theorem zero_fix_iffDrp (n : Nat) (p : Times) : fixDrp n p = 0 ↔ ∀ i, i<n → p i ≠ i := by sorry
theorem cycle_sourceDrp {n : Nat} {p : Times} (h : permDrp n p) (z : fixDrp n p = 0)
    (i : Nat) (hi : i<n) : ∃ j ∈ sourcesDrp n p, sameDrp n p i j := by sorry
def pairDrp (n : Nat) (p : Times) := ∃ a b,
  sourcesDrp n p = [a,b] ∧ ¬sameDrp n p a b ∧
  ∀ i, i<n → sameDrp n p i a ∨ sameDrp n p i b
theorem pair_iffDrp {n : Nat} {p : Times} (h : permDrp n p)
    (d : dropsDrp n p = 2) (z : fixDrp n p = 0) : pairDrp n p ↔ ¬ singleDrp n p := by sorry
noncomputable def doubleMarkDrp (n : Nat) (p : Times) : Nat :=
  @ite Nat (pairDrp n p) (Classical.propDecidable _) 1 0
noncomputable def twinsDrp (n : Nat) :=
  sigma (permsDrp n) (fun p => doubleMarkDrp n p * hitsDrp n 2 0 p)
theorem split_countDrp (n : Nat) : cycDrp n 2 + twinsDrp n = derDrp n 2 := by sorry
theorem single_doubleDrp (n : Nat) (hn : 3 ≤ n) :
    cycDrp n 2 = 2^(n-1) - n ∧ twinsDrp n = 2^(n-1) - 1 - n := by sorry
def iterateDrp (p : Times) (i : Nat) : Nat → Nat
  | 0 => i
  | k+1 => p (iterateDrp p i k)
theorem pointwiseDrp (l : List Nat) (f g : Times) (u : ∀ i ∈ l, f i ≤ g i)
    (e : sigma l f = sigma l g) : ∀ i ∈ l, f i = g i := by sorry
theorem same_orbitDrp {n : Nat} {p : Times} (h : permDrp n p) (i j : Nat) (hi : i<n) :
    sameDrp n p i j ↔ ∃ k, iterateDrp p i k = j := by sorry
def exampleDrp (r : Nat) : Times := fun i =>
  if r ≤ i then i else if i = 0 then 2 else if i = 1 then 0 else if i+1 = r then 1 else i+1
theorem example_permDrp (r : Nat) (hr : 3 ≤ r) : permDrp r (exampleDrp r) := by sorry
theorem example_singleDrp (r : Nat) (hr : 3 ≤ r) : singleDrp r (exampleDrp r) := by sorry
theorem example_statsDrp (r : Nat) (hr : 3 ≤ r) :
    exampleDrp r ∈ permsDrp r ∧ dropsDrp r (exampleDrp r) = 2 ∧ fixDrp r (exampleDrp r) = 0 := by sorry
end Circle
