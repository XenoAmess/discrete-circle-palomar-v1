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
omit [NeZero n] in
theorem comm (x y : Fin n) : x + y = y + x := by sorry
omit [NeZero n] in
theorem assoc (x y z : Fin n) : x + y + z = x + (y + z) := by sorry
theorem ai (x : Fin n) : x + inv x = 0 := by sorry
theorem cancel (x y : Fin n) : x + y + inv y = x := by sorry
theorem cancel' (x y : Fin n) : x + inv y + y = x := by sorry
theorem move (x y z : Fin n) : x + y = z ↔ x = z + inv y := by sorry
theorem plus_one (k : Nat) :
    Fin.ofNat n (k+1) = Fin.ofNat n k + 1 := by sorry
def tot {α : Type} (xs : List α) (f : α → Int) := (xs.map f).sum
theorem tn {α : Type} (f : α → Int) : tot [] f = 0 := by sorry
theorem tc {α : Type} (x : α) (xs : List α) (f : α → Int) :
    tot (x::xs) f = f x + tot xs f := by sorry
def S (f : Fin n → Int) := tot (List.finRange n) f
omit [NeZero n] in
theorem sadd (f g : Profile n) :
    S (fun x => f x + g x) = S f + S g := by sorry
omit [NeZero n] in
theorem smul (a : Int) (f : Profile n) :
    S (fun x => a * f x) = a * S f := by sorry
omit [NeZero n] in
theorem ssub (f g : Profile n) :
    S (fun x => f x - g x) = S f - S g := by sorry
omit [NeZero n] in
theorem scon (a : Int) : S (n:=n) (fun _ => a) = n * a := by sorry
omit [NeZero n] in
theorem sum_swap (f : Fin n → Fin n → Int) :
    S (fun x => S (f x)) = S (fun y => S (fun x => f x y)) := by sorry
omit [NeZero n] in
theorem pick (v : Fin n) (f : Profile n) :
    S (fun x => hit x v * f x) = f v := by sorry
theorem shift (t : Fin n) (f : Profile n) :
    S (fun x => f (x+t)) = S f := by sorry
def D (f : Profile n) (x : Fin n) := f x - f (x + inv 1)
theorem darc (s : Fin n) (k : Nat) (x : Fin n) :
    D (arc s k) x = hit s x - hit (s + Fin.ofNat n k) x := by sorry
theorem mass (s : Fin n) (k : Nat) : S (arc s k) = k := by sorry
theorem flat (f : Profile n) (h : ∀ v, D f v = 0) (x t : Fin n) : f (x+t) = f x := by sorry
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
theorem put_comm (f : Profile n) (a b : Tile) (s t : Fin n) :
    put (put f a s) b t = put (put f b t) a s := by sorry
theorem dput (f : Profile n) (a : Tile) (s v : Fin n) :
    D (put f a s) v = D f v + sign a * (hit s v - hit s (v + inv (Fin.ofNat n (len a)))) := by sorry
def rot (t : Fin n) (f : Profile n) : Profile n := fun x => f (x+t)
theorem rot_put (t : Fin n) (f : Profile n) (a : Tile) (s : Fin n) :
    rot t (put f a (s+t)) = put (rot t f) a s := by sorry
def exactTwo (f : Profile n) : Int :=
  if (List.finRange n).all (fun x => f x == 2) then 1 else 0
omit [NeZero n] in
theorem two_spec (f : Profile n) :
    exactTwo f = if (∀ x, f x = 2) then 1 else 0 := by sorry
theorem two_rot (f : Profile n) (t : Fin n) : exactTwo (rot t f) = exactTwo f := by sorry
def C : List Tile → Profile n → Int
  | [], f => exactTwo f
  | a::as, f => S (fun s => C as (put f a s))
theorem C_rot (as : List Tile) (f : Profile n) (t : Fin n) :
    C as (rot t f) = C as f := by sorry
theorem C_flat (a : Tile) (as : List Tile) (f : Profile n)
    (h : ∀ v, D f v = 0) : C (a::as) f = n * C as (put f a 0) := by sorry
def omitSum : List Tile → (Tile → List Tile → Int) → Int
  | [], _ => 0
  | a::as, F => F a as + omitSum as (fun b bs => F b (a::bs))
omit [NeZero n] in
theorem omit_exchange (as : List Tile) (F : Fin n → Tile → List Tile → Int) :
    S (fun s => omitSum as (F s)) = omitSum as (fun a bs => S (fun s => F s a bs)) := by sorry
abbrev Counter (n : Nat) := List Tile → Profile n → Int
def term (K : Counter n) (v : Fin n) (f : Profile n) (a : Tile) (bs : List Tile) :=
  sign a * (K bs (put f a (v + inv (Fin.ofNat n (len a)))) - K bs (put f a v))
theorem sum_term (v : Fin n) (f : Profile n) (a b : Tile) (bs : List Tile) :
    S (fun s => term C v (put f a s) b bs) = term C v f b (a::bs) := by sorry
theorem strip (v : Fin n) (f : Profile n) (a : Tile) (as : List Tile) :
    S (fun s => D (put f a s) v * C as (put f a s)) =
      D f v * C (a::as) f - term C v f a as := by sorry
theorem conservation (as : List Tile) (f : Profile n) (v : Fin n) :
    D f v * C as f = omitSum as (term C v f) := by sorry
def pivot (f : Profile n) : Option (Fin n) :=
  (List.finRange n).find? (fun v => D f v != 0)
def solve : Nat → Counter n
  | 0, _, f => exactTwo f
  | _+1, [], f => exactTwo f
  | k+1, a::as, f =>
    match pivot f with
    | none => (n : Int) * solve k as (put f a 0)
    | some v => omitSum (a::as) (term (solve k) v f) / D f v
theorem omit_congr (as : List Tile) (F G : Tile → List Tile → Int)
    (h : ∀ a bs, bs.length + 1 = as.length → F a bs = G a bs) :
    omitSum as F = omitSum as G := by sorry
theorem solve_correct (k : Nat) (as : List Tile) (f : Profile n) (h : as.length ≤ k) :
    solve k as f = C as f := by sorry
def covered (f : Profile n) : Int :=
  if (List.finRange n).all (fun x => 2 ≤ f x) then 1 else 0
omit [NeZero n] in
theorem covered_spec (f : Profile n) :
    covered f = if (∀ x, 2 ≤ f x) then 1 else 0 := by sorry
omit [NeZero n] in
theorem vanishes (g : Profile n) (h : ∀ x, 0 ≤ g x) (z : S g = 0) (x : Fin n) : g x = 0 := by sorry
theorem excess (f : Profile n) (m : S f = 2 * (n : Int) + 1)
    (h : ∀ x, 2 ≤ f x) (s : Fin n) :
    exactTwo (put f none s) = f s - 2 := by sorry
theorem completion (f : Profile n) (m : S f = 2 * (n : Int) + 1) :
    C [none] f = covered f := by sorry
def placements : List Nat → Profile n → Int
  | [], f => covered f
  | a::as, f => S (fun s => placements as (fun x => f x + arc s a x))
def augment (ls : List Nat) := ls.map some ++ [none]
theorem reduce_cover (ls : List Nat) (f : Profile n)
    (m : S f + (ls.sum : Int) = 2 * (n : Int) + 1) :
    C (augment ls) f = placements ls f := by sorry
def count (n : Nat) [NeZero n] (a : Nat) (ls : List Nat) : Int :=
  solve (ls.length+1) (augment ls) (arc (0 : Fin n) a)
theorem exact_count (n : Nat) [NeZero n] (a : Nat) (ls : List Nat)
    (h : a + ls.sum = 2*n + 1) :
    count n a ls = placements ls (arc (0 : Fin n) a) := by sorry
theorem overlap : placements [2,4,4] (arc (0 : Fin 5) 1) = 24 := by sorry
theorem units : placements [1,1,1,1] (arc (0 : Fin 2) 1) = 10 := by sorry
theorem all_starts (n : Nat) [NeZero n] (a : Nat) (ls : List Nat)
    (h : a + ls.sum = 2*n + 1) :
    placements (a::ls) (fun _ : Fin n => 0) = (n : Int) * count n a ls := by sorry
theorem full_walk (s : Fin n) (x : Fin n) : arc s n x = 1 := by sorry
theorem complement (s x : Fin n) : arc (s+1) (n-1) x = 1 - hit s x := by sorry
theorem higher : placements [2,2,2,2,3] (arc (0 : Fin 6) 2) = 420 := by sorry
theorem three_groups : placements [2,4,4,6] (arc (0 : Fin 8) 1) = 144 := by sorry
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
theorem Jumps.extend {j : Jumps n} {f : Profile n} (h : j.valid f)
    (a : Tile) (s : Fin n) : (j.add a s).valid (put f a s) := by sorry
theorem Jumps.no_jump {j : Jumps n} {f : Profile n} (h : j.valid f)
    (p : j.find = none) (v : Fin n) : D f v = 0 := by sorry
theorem Jumps.nonzero {j : Jumps n} {f : Profile n} (h : j.valid f) (v : Fin n)
    (p : j.find = some v) : D f v ≠ 0 := by sorry
def remaining (ls : List Tile) :=
  tot ls (fun a => sign a * (len a : Int))
theorem mass_put (f : Profile n) (a : Tile) (s : Fin n) :
    S (put f a s) = S f + sign a * (len a : Int) := by sorry
theorem omit_mass (ls : List Tile) (F G : Tile → List Tile → Int)
    (h : ∀ a bs, bs.length + 1 = ls.length →
      remaining bs + sign a * (len a : Int) = remaining ls → F a bs = G a bs) :
    omitSum ls F = omitSum ls G := by sorry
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
theorem collect_sum (ls : List Tile) (F : Tile → List Tile → Stats) :
    (collect ls F).answer = omitSum ls (fun a bs => (F a bs).answer) := by sorry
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
theorem leaf_correct (j : Jumps n) (f : Profile n) (h : j.valid f)
    (m : S f + remaining [] = 2 * (n : Int)) : (leaf j).answer = C [] f := by sorry
theorem run_correct (k : Nat) (ls : List Tile) (j : Jumps n) (f : Profile n)
    (hj : j.valid f) (m : S f + remaining ls = 2 * (n : Int)) (hk : ls.length ≤ k) :
    (run k ls j).answer = C ls f := by sorry
theorem rem_aug (ls : List Nat) : remaining (augment ls) = (ls.sum : Int) - 1 := by sorry
def fast (n : Nat) [NeZero n] (a : Nat) (ls : List Nat) :=
  let j : Jumps n := ⟨[],fun _ => 0⟩
  run (ls.length+1) (augment ls) (j.add (some a) 0)
theorem fast_correct (n : Nat) [NeZero n] (a : Nat) (ls : List Nat)
    (h : a + ls.sum = 2*n+1) :
    (fast n a ls).answer = placements ls (arc (0 : Fin n) a) := by sorry
def leavesMax : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*(leavesMax k+leavesMax k)
def nodesMax : Nat → Nat
  | 0 => 1
  | k+1 => 1+(k+1)*(nodesMax k+nodesMax k)
def factorial : Nat → Nat
  | 0 => 1
  | k+1 => (k+1) * factorial k
theorem full_leaves (k : Nat) : leavesMax k = 2^k * factorial k := by sorry
theorem collect_bound (ls : List Tile) (F : Tile → List Tile → Stats)
    (l m : Nat) (h : ∀ a bs, bs.length+1 = ls.length →
      (F a bs).leaves ≤ l ∧ (F a bs).nodes ≤ m) :
    (collect ls F).leaves ≤ ls.length*l ∧ (collect ls F).nodes ≤ ls.length*m := by sorry
theorem run_size (k : Nat) (ls : List Tile) (j : Jumps n) (he : ls.length = k) :
    (run k ls j).leaves ≤ leavesMax k ∧ (run k ls j).nodes ≤ nodesMax k := by sorry
theorem fast_size (n : Nat) [NeZero n] (a : Nat) (ls : List Nat) :
    (fast n a ls).leaves ≤ 2^(ls.length+1) * factorial (ls.length+1) ∧
    (fast n a ls).nodes ≤ nodesMax (ls.length+1) := by sorry
theorem trillion :
    placements [500000000000,500000000000,500000000001]
      (arc (0 : Fin 1000000000000) 500000000000) = 5999999999994 := by sorry
theorem opposite_signs :
    let f := arc (0 : Fin 4) 3
    term C 0 f (some 1) [some 3,some 2,none] = 5 ∧
    term C 0 f none [some 3,some 2,some 1] = 4 ∧
    placements [3,2,1] f = 18 := by sorry
theorem reversal :
    placements [2,4,5] (arc (0 : Fin 6) 2) = 26 ∧
    placements [3,3,5] (arc (0 : Fin 6) 2) = 24 ∧
    placements [3,4,4] (arc (0 : Fin 6) 2) = 26 ∧
    placements [3,3,4] (arc (0 : Fin 6) 3) = 30 := by sorry
def pairs (n a b c d : Nat) :=
  (if a+b=n then 1 else 0)+(if a+c=n then 1 else 0)+
  (if a+d=n then 1 else 0)+(if b+c=n then 1 else 0)+
  (if b+d=n then 1 else 0)+(if c+d=n then 1 else 0)+
  (if a=1 then 1 else 0)+(if b=1 then 1 else 0)+
  (if c=1 then 1 else 0)+(if d=1 then 1 else 0)
theorem pair_moves (t : Nat) (h : 3 ≤ t) :
    pairs (2*t) (t-1) (t-1) (t+1) (t+2) = 2 ∧
    pairs (2*t) (t-1) t t (t+2) = 1 ∧
    pairs (2*t) (t-1) t (t+1) (t+1) = 2 ∧
    pairs (2*t) t t t (t+1) = 3 := by sorry
theorem pair_range (n a b c d : Nat)
    (ha : 0 < a ∧ a < n) (hb : 0 < b ∧ b < n)
    (hc : 0 < c ∧ c < n) (hd : 0 < d ∧ d < n)
    (h : a + b + c + d = 2*n+1) :
    let p := pairs n a b c d
    (n=3 ∧ p=4) ∨ (n=4 ∧ p=3) ∨ (n=5 ∧ 2≤p ∧ p≤3) ∨
    (n=6 ∧ 1≤p ∧ p≤3) ∨ (7≤n ∧ p≤3) := by sorry
def score (n p : Nat) : Int := 24 + (2*(n:Int)-12)*p + (p:Int)*(p-1 : Int)
theorem score_range (n a b c d : Nat)
    (ha : 0 < a ∧ a < n) (hb : 0 < b ∧ b < n)
    (hc : 0 < c ∧ c < n) (hd : 0 < d ∧ d < n)
    (h : a + b + c + d = 2*n+1) :
    let p := pairs n a b c d
    let x := score n p
    (n=3 → x=12) ∧ (n=4 → x=18) ∧
    (n=5 → (x=22 ∧ p=2) ∨ (x=24 ∧ p=3)) ∧
    (n=6 → (x=24 ∧ p=1) ∨ (x=26 ∧ p=2) ∨ (x=30 ∧ p=3)) ∧
    (7≤n → 24 ≤ x ∧ x ≤ 6*(n:Int)-6 ∧
      (x=24 ↔ p=0) ∧ (x=6*(n:Int)-6 ↔ p=3)) := by sorry
theorem score_witness (n : Nat) :
    (4 ≤ n → pairs n 1 2 (n-1) (n-1) = 3) ∧
    (7 ≤ n → pairs n 3 3 (n-4) (n-1) = 0) ∧
    pairs 5 2 2 3 4 = 2 ∧ pairs 6 2 3 3 5 = 1 := by sorry
theorem score_moves (t : Nat) (h : 3 ≤ t) :
    score (2*t) (pairs (2*t) (t-1) t t (t+2)) <
      score (2*t) (pairs (2*t) (t-1) (t-1) (t+1) (t+2)) ∧
    score (2*t) (pairs (2*t) (t-1) t (t+1) (t+1)) <
      score (2*t) (pairs (2*t) t t t (t+1)) := by sorry
theorem unit_transfer :
    placements [699,400,602] (arc (0 : Fin 1000) 300) = 24 ∧
    placements [700,400,601] (arc (0 : Fin 1000) 300) = 2012 ∧
    placements [13,8,14] (arc (0 : Fin 20) 6) = 52 ∧
    placements [14,8,13] (arc (0 : Fin 20) 6) = 52 := by sorry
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
omit [NeZero n] in
theorem ticks_perm {a b : List (Fin n)} (h : a.Perm b) (v : Fin n) :
    ticks a v = ticks b v := by sorry
omit [NeZero n] in
theorem ticks_pos (a : List (Fin n)) (v : Fin n) : 0 ≤ ticks a v := by sorry
omit [NeZero n] in
theorem ticks_missing (a : List (Fin n)) (v : Fin n) (h : v ∉ a) : ticks a v = 0 := by sorry
theorem visits_mass (w : Walks n) : S (visits w) = span w := by sorry
theorem visits_nonneg (w : Walks n) (v : Fin n) : 0 ≤ visits w v := by sorry
theorem visits_flow (w : Walks n) (v : Fin n) :
    D (visits w) v = ticks (w.map Prod.fst) v - ticks (ends w) v := by sorry
theorem same_flow (f g : Profile n) (m : S f = S g)
    (d : ∀ v, D f v = D g v) : f = g := by sorry
theorem reach (f : Profile n) (x : Fin n) (a b : List (Fin n))
    (d : ∀ v, D f v = ticks (x::a) v - ticks b v)
    (k fuel : Nat) (m : S f = (k : Int) + fuel)
    (ok : ∀ v, arc x k v ≤ f v) :
    ∃ j : Nat, x + Fin.ofNat n j ∈ b ∧ ∀ v, arc x j v ≤ f v := by sorry
theorem decompose (a b : List (Fin n)) (f : Profile n)
    (d : ∀ v, D f v = ticks a v - ticks b v)
    (h : ∀ v, 0 ≤ f v) (m : S f < n) (len : a.length = b.length) :
    ∃ w : Walks n, w.map Prod.fst = a ∧ (ends w).Perm b ∧ visits w = f := by sorry
theorem slack_matching (w : Walks n) (s : Nat) (m : span w = 2*n+s) (hs : s < n) :
    (∀ v, 2 ≤ visits w v) ↔
    ∃ g : Walks n, g.map Prod.fst = w.map Prod.fst ∧ (ends g).Perm (ends w) ∧ span g = s := by sorry
theorem exchange_contact (x y : Fin n) (i j a b : Nat)
    (h : x + Fin.ofNat n i = y + Fin.ofNat n j) :
    let old : Walks n := [(x,i+a),(y,j+b)]
    let alt : Walks n := [(x,i+b),(y,j+a)]
    span old = span alt ∧ (ends old).Perm (ends alt) ∧ visits old = visits alt := by sorry
def multiplicity (xs : List Nat) := (xs.map Nat.succ).prod
theorem few_choices (xs : List Nat) (h : xs.sum ≤ 1) :
    multiplicity xs = xs.sum+1 := by sorry
theorem contact_bound (xs : List Nat) :
    2*(multiplicity xs-1) ≤ multiplicity xs * xs.sum ∧
    (2*(multiplicity xs-1) = multiplicity xs * xs.sum ↔ xs.sum ≤ 1) := by sorry
theorem block_budget (n s : Nat) (h : 0 < n) (xs : List Nat)
    (positive : ∀ x ∈ xs, 0 < x) (mass_eq : xs.sum = 2*n+s)
    (feasible : (xs.map (fun x => x % n)).sum = s) :
    (xs.map (fun x => x / n)).sum = 2 ∧ xs.length ≤ 2+s := by sorry
def smallResidue (n s w : Nat) :=
  w ≤ s ∨ (n ≤ w ∧ w ≤ n+s) ∨ (2*n ≤ w ∧ w ≤ 2*n+s)
theorem residue_intervals (n s w : Nat) (hs : s < n) (hw : w ≤ 2*n+s) :
    w%n ≤ s ↔ smallResidue n s w := by sorry
theorem transfer_splits (t s u : Nat) (hs : s<t) (hu : u≤s+1) :
    let n := 10*t
    let a := 3*t
    let b := 7*t+u-1
    let c := 4*t
    let d := 6*t+s+1-u
    a+b+c+d = 2*n+s ∧
    (0<a ∧ a<n ∧ 0<b ∧ b<n ∧ 0<c ∧ c<n ∧ 0<d ∧ d<n) ∧
    ¬smallResidue n s a ∧ ¬smallResidue n s b ∧
    ¬smallResidue n s c ∧ ¬smallResidue n s d ∧
    (smallResidue n s (a+b) ↔ 0<u) ∧ ¬smallResidue n s (a+c) ∧
    (smallResidue n s (a+d) ↔ u=0 ∧ s+1=t) := by sorry
theorem placements_rot (ls : List Nat) (f : Profile n) (t : Fin n) :
    placements ls (rot t f) = placements ls f := by sorry
theorem any_total (a : Nat) (ls : List Nat) :
    placements (a::ls) (fun _ : Fin n => 0) =
    (n:Int)*placements ls (arc 0 a : Profile n) := by sorry
end Circle
namespace Circle
abbrev Block := List Nat
abbrev Blocks := List Block
def cuts : Block → List (Block × Block)
  | [] => [([],[])]
  | x::xs => (cuts xs).map (fun p => (x::p.1,p.2)) ++
              (cuts xs).map (fun p => (p.1,x::p.2))
def sigma {α : Type} (l : List α) (g : α → Nat) := (l.map g).sum
theorem cuts_size (xs : Block) : (cuts xs).length = 2^xs.length := by sorry
theorem split_data (xs : Block) (p : Block × Block) (hp : p ∈ cuts xs) :
    p.1.sum + p.2.sum = xs.sum ∧ p.1.length + p.2.length = xs.length := by sorry
theorem sigma_mul {α : Type} (xs : List α) (f : α → Nat) (c : Nat) :
    sigma xs (fun x => c*f x) = c*sigma xs f := by sorry
theorem choices_all (xs : Block) :
    sigma (cuts xs) (fun p => (cuts p.1).length) = 3^xs.length := by sorry
def partitions : Nat → Block → List Blocks
  | _, [] => [[]]
  | 0, _::_ => []
  | k+1, x::xs =>
    (cuts xs).flatMap fun p => (partitions k p.2).map ((x::p.1) :: ·)
def res (n : Nat) (a : Block) := a.sum % n
theorem parts_data (n k : Nat) (xs : Block) (bs : Blocks)
    (h : bs ∈ partitions k xs) :
    sigma bs List.length = xs.length ∧ sigma bs (res n) % n = res n xs := by sorry
theorem feasible_step (n : Nat) (_hn : 0<n) (a : Block) (v s t : Nat)
    (h : v%n = t) (hs : s<n) :
    res n a + v = s ↔ res n a + t = s ∧ v=t := by sorry
def interaction (n : Nat) (a b : Block) : Nat :=
  (a.length+res n a)*b.length+a.length*res n b
def pairSum (n : Nat) : Blocks → Nat
  | [] => 0
  | a::bs => sigma bs (interaction n a) + pairSum n bs
def crossWeight (n : Nat) (a v : Block) : Nat :=
  (a.length+res n a)*v.length+a.length*res n v
theorem cross_sum (n : Nat) (a : Block) (ys : Blocks) :
    sigma ys (interaction n a) =
      (a.length+res n a)*sigma ys List.length+a.length*sigma ys (res n) := by sorry
def blockMass (n : Nat) (w : Block → Nat) (bs : Blocks) : Nat :=
  n^bs.length * (bs.map w).prod
def directPair (n : Nat) (w : Block → Nat) (s : Nat) (bs : Blocks) : Nat × Nat :=
  if sigma bs (res n) = s then
    (blockMass n w bs, blockMass n w bs * pairSum n bs)
  else (0,0)
def bump (k c : Nat) (p : Nat × Nat) := (k*p.1, k*(p.2+c*p.1))
def liftBlock (n : Nat) (w : Block → Nat) (s : Nat) (a v : Block) (p : Nat × Nat) :=
  if res n a + res n v = s then bump (n*w a) (crossWeight n a v) p else (0,0)
theorem direct_step (n : Nat) (hn : 0<n) (w : Block → Nat) (s : Nat) (hs : s<n)
    (a v : Block) (k : Nat) (bs : Blocks) (hb : bs ∈ partitions k v) :
    directPair n w s (a::bs) =
    liftBlock n w s a v (directPair n w (res n v) bs) := by sorry
def plusPair (x y : Nat × Nat) := (x.1+y.1,x.2+y.2)
def sumPairs {α : Type} (l : List α) (f : α → Nat × Nat) :=
  (sigma l fun x => (f x).1, sigma l fun x => (f x).2)
theorem pair_cons {α : Type} (x : α) (l : List α) (f : α → Nat × Nat) :
    sumPairs (x::l) f = plusPair (f x) (sumPairs l f) := by sorry
theorem pair_map {α β : Type} (l : List α) (g : α → β) (f : β → Nat × Nat) :
    sumPairs (l.map g) f = sumPairs l (fun a => f (g a)) := by sorry
theorem pair_flat {α β : Type} (l : List α) (g : α → List β) (f : β → Nat × Nat) :
    sumPairs (l.flatMap g) f = sumPairs l (fun a => sumPairs (g a) f) := by sorry
theorem pair_congr {α : Type} (l : List α) (f g : α → Nat × Nat)
    (h : ∀ x ∈ l, f x = g x) : sumPairs l f = sumPairs l g := by sorry
theorem lift_sum (n : Nat) (w : Block → Nat) (s : Nat) (a v : Block)
    (ys : List Blocks) (f : Blocks → Nat × Nat) :
    sumPairs ys (fun bs => liftBlock n w s a v (f bs)) =
    liftBlock n w s a v (sumPairs ys f) := by sorry
def partDP (n : Nat) (w : Block → Nat) : Nat → Block → Nat × Nat
  | _, [] => (1,0)
  | 0, _::_ => (0,0)
  | k+1, x::xs => sumPairs (cuts xs) (fun p =>
      liftBlock n w (res n (x::xs)) (x::p.1) p.2 (partDP n w k p.2))
theorem dp_exact (n : Nat) (hn : 0<n) (w : Block → Nat) (k : Nat) (xs : Block) :
    partDP n w k xs =
    sumPairs (partitions k xs) (directPair n w (res n xs)) := by sorry
theorem flat_eq {α β : Type} (l : List α) (f g : α → List β)
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by sorry
theorem partitions_stable (xs : Block) (k : Nat) (h : xs.length ≤ k) :
    partitions k xs = partitions xs.length xs := by sorry
def unscaled (n : Nat) (w : Block → Nat) (s : Nat) (bs : Blocks) : Nat × Nat :=
  if sigma bs (res n) = s then
    (n^(bs.length-1)*(bs.map w).prod,
     n^(bs.length-2)*(bs.map w).prod * pairSum n bs)
  else (0,0)
theorem scale_blocks (n : Nat) (w : Block → Nat) (s : Nat) (bs : Blocks)
    (h : bs ≠ []) :
    directPair n w s bs =
    let r := unscaled n w s bs
    (n*r.1,n^2*r.2) := by sorry
theorem scale_sum (n : Nat) (w : Block → Nat) (s : Nat) (L : List Blocks)
    (h : ∀ bs ∈ L, bs ≠ []) :
    sumPairs L (directPair n w s) =
    let r := sumPairs L (unscaled n w s)
    (n*r.1,n^2*r.2) := by sorry
theorem partition_bounds_dp (n : Nat) (hn : 0<n) (w : Block → Nat) (xs : Block)
    (h : xs ≠ []) :
    let r := sumPairs (partitions xs.length xs) (unscaled n w (res n xs))
    partDP n w xs.length xs = (n*r.1,n^2*r.2) := by sorry
def firstChoices : Block → Nat
  | [] => 0
  | _::xs => (cuts xs).length
theorem first_bound (xs : Block) :
    sigma (cuts xs) (fun p => firstChoices p.1) ≤ 3^xs.length := by sorry
theorem pair_kernel (n : Nat) (a b : Block) :
    interaction n a b =
    a.length*b.length + b.length*res n a + a.length*res n b := by sorry
def splitMask : Block → List Bool → Block × Block
  | [], _ => ([],[])
  | _::_, [] => ([],[])
  | x::xs, b::bs =>
    let t := splitMask xs bs
    if b then (x::t.1,t.2) else (t.1,x::t.2)
def allMasks : Nat → List (List Bool)
  | 0 => [[]]
  | k+1 => (allMasks k).map (true::·) ++ (allMasks k).map (false::·)
theorem mask_cuts (xs : Block) :
    cuts xs = (allMasks xs.length).map (splitMask xs) := by sorry
theorem mask_members (m : Nat) (l : List Bool) : l ∈ allMasks m ↔ l.length = m := by sorry
theorem mask_nodup (m : Nat) : (allMasks m).Nodup := by sorry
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
omit [NeZero n] in
theorem trace_join (t h : E → V) (x y : V) (u v : List E) :
    traceWalk t h x (u++v) y ↔ ∃ z, traceWalk t h x u z ∧ traceWalk t h z v y := by sorry
theorem gain_append (d : E → Fin n) (u v : List E) :
    gainSum d (u++v) = gainSum d u + gainSum d v := by sorry
omit [NeZero n] in
theorem split_repeat (t : E → V) (es : List E) (h : ¬(es.map t).Nodup) :
    ∃ a b c u v, es=a++u::(b++v::c) ∧ t u=t v := by sorry
theorem closed_zero (t h : E → V) (d : E → Fin n) (test : simpleTest t h d)
    (w : List E) (x : V) (hw : traceWalk t h x w x) : gainSum d w = 0 := by sorry
theorem propagate (t h : E → V) (d : E → Fin n) (f : V → Fin n)
    (hf : respects t h d f) (x y : V) (w : List E) (hw : traceWalk t h x w y) :
    f y = f x + gainSum d w := by sorry
theorem consistent_cycles (t h : E → V) (d : E → Fin n)
    (conn : pathsExist t h) (root : V) :
    simpleTest t h d ↔ ∀ p : Fin n, ∃ f : V → Fin n,
      (respects t h d f ∧ f root=p) ∧
      ∀ g : V → Fin n, respects t h d g → g root=p → g=f := by sorry
def flux (t h : E → V) (xs : List E) (f : V → Int) :=
  tot xs (fun e => f (t e)-f (h e))
def balanced (t h : E → V) (xs : List E) := ∀ f, flux t h xs f = 0
def joined (t h : E → V) (xs : List E) :=
  ∀ P : V → Prop, (∀ e ∈ xs, P (t e) ↔ P (h e)) → ∀ x y, P x → P y
theorem flux_perm (t h : E → V) (a b : List E) (p : a.Perm b) (f : V → Int) :
    flux t h a f = flux t h b f := by sorry
theorem flux_append (t h : E → V) (a b : List E) (f : V → Int) :
    flux t h (a++b) f = flux t h a f + flux t h b f := by sorry
theorem flux_trace (t h : E → V) (a : List E) (f : V → Int)
    (x y : V) (w : traceWalk t h x a y) :
    flux t h a f = f x - f y := by sorry
theorem flux_closed (t h : E → V) (xs : List E) (P : V → Prop)
    (cl : ∀ e ∈ xs, P (t e) → P (h e))
    (b : balanced t h xs) : ∀ e ∈ xs, P (t e) ↔ P (h e) := by sorry
theorem strong_connected (t h : E → V) (xs : List E)
    (b : balanced t h xs) (j : joined t h xs) : pathsExist t h := by sorry
theorem take_trail (t h : E → V) (k : Nat) (xs : List E) (l : xs.length ≤ k)
    (a b : V) (p : ∀ f, flux t h xs f = f a - f b) :
    ∃ w ys, xs.Perm (w++ys) ∧ traceWalk t h a w b := by sorry
def seenVertex (t : E → V) (x : V) (w : List E) (z : V) :=
  z=x ∨ ∃ e ∈ w, t e=z
theorem split_seen (t h : E → V) (x z : V) (w : List E)
    (hw : traceWalk t h x w x) (hz : seenVertex t x w z) :
    ∃ u v, w=u++v ∧ traceWalk t h x u z ∧ traceWalk t h z v x := by sorry
theorem head_seen (t h : E → V) (x : V) (w : List E) (hw : traceWalk t h x w x)
    (e : E) (he : e ∈ w) : seenVertex t x w (h e) := by sorry
theorem euler_tour (t h : E → V) (xs : List E)
    (bal : balanced t h xs) (conn : joined t h xs) (x : V) :
    ∃ w, xs.Perm w ∧ traceWalk t h x w x := by sorry
def diagramVisits (t : E → V) (b : E → Nat) (f : V → Fin n)
    (xs : List E) (p : Fin n) := tot xs (fun e => arc (f (t e)) (b e) p)
theorem diagram_mass (t : E → V) (b : E → Nat) (f : V → Fin n) (xs : List E) :
    S (diagramVisits t b f xs) = tot xs (fun e => (b e : Int)) := by sorry
theorem diagram_flux (t h : E → V) (b : E → Nat) (f : V → Fin n)
    (xs : List E) (q : respects t h (fun e => Fin.ofNat n (b e)) f) (p : Fin n) :
    D (diagramVisits t b f xs) p = flux t h xs (fun v => hit (f v) p) := by sorry
theorem visits_at_least (s v : Fin n) (k : Nat) (hk : 0<k) :
    hit s v ≤ arc s k v := by sorry
def outCount [DecidableEq V] (t : E → V) (xs : List E) (x : V) :=
  tot xs (fun e => if t e=x then 1 else 0)
theorem diagram_degree [DecidableEq V] (t h : E → V) (b : E → Nat)
    (xs : List E) (a : balanced t h xs) (pos : ∀ e, 0<b e)
    (f : V → Fin n) (q : respects t h (fun e => Fin.ofNat n (b e)) f) (v : V) :
    n * outCount t xs v ≤ tot xs (fun e => (b e : Int)) := by sorry
theorem degree_three [DecidableEq V] (t h : E → V) (b : E → Nat)
    (xs : List E) (a : balanced t h xs) (j : joined t h xs)
    (pos : ∀ e, 0<b e) (test : simpleTest t h (fun e => Fin.ofNat n (b e)))
    (bound : tot xs (fun e => (b e : Int)) ≤ 3*(n:Int)) (v : V) :
    outCount t xs v ≤ 3 := by sorry
theorem out_count_eq [DecidableEq V] (t : E → V) (xs : List E) (v : V) :
    outCount t xs v = ((xs.map t).count v : Int) := by sorry
theorem balance_counts [DecidableEq V] (t h : E → V) (xs : List E) :
    balanced t h xs ↔ ∀ v, outCount t xs v = outCount h xs v := by sorry
theorem cycle_mod (b : E → Nat) (w : List E) :
    gainSum (fun i => Fin.ofNat n (b i)) w = 0 ↔ n ∣ (w.map b).sum := by sorry
theorem cycle_lower (b : E → Nat) (w : List E) (pos : ∀ e, 0 < b e)
    (ne : w ≠ []) (zero : gainSum (fun i => Fin.ofNat n (b i)) w = 0) :
    n ≤ (w.map b).sum := by sorry
def cycleList (t h : E → V) (ws : List (List E)) :=
  ∀ w ∈ ws, w ≠ [] ∧ (w.map t).Nodup ∧ ∃ z, traceWalk t h z w z
theorem cycle_decomposition (t h : E → V) (w : List E) (x : V)
    (q : traceWalk t h x w x) :
    ∃ ws : List (List E), w.Perm ws.flatten ∧ cycleList t h ws := by sorry
theorem cycle_occurrences [DecidableEq V] (t h : E → V) (w : List E) (ws : List (List E))
    (p : w.Perm ws.flatten) (c : cycleList t h ws) (v : V) :
    outCount t w v = tot ws (fun u => if v ∈ u.map t then 1 else 0) := by sorry
end Circle
namespace Circle
variable {n : Nat} [NeZero n]
def dif (x y : Fin n) : Profile n := fun v => hit x v - hit y v
def stepD (f : Profile n) (a x : Fin n) : Profile n :=
  fun v => f v + (hit x v - hit (x+a) v)
def Bal : List (Fin n) → Profile n → Int
  | [], f => if (List.finRange n).all (fun v => f v == 0) then 1 else 0
  | a::as, f => S (fun x => Bal as (stepD f a x))
omit [NeZero n] in
theorem bal_nil (f : Profile n) :
    Bal [] f = if (∀ x, f x=0) then 1 else 0 := by sorry
theorem bal_rot (as : List (Fin n)) (f : Profile n) (t : Fin n) :
    Bal as (rot t f) = Bal as f := by sorry
omit [NeZero n] in
theorem bal_zero (as : List (Fin n)) (f : Profile n) (x : Fin n)
    (h : (as.length:Int) < f x) : Bal as f = 0 := by sorry
omit [NeZero n] in
theorem step_comm (f : Profile n) (a b s t : Fin n) :
    stepD (stepD f a s) b t = stepD (stepD f b t) a s := by sorry
def diffB (as : List (Fin n)) (f : Profile n) (a : Fin n) :=
  Bal as (stepD f a (inv a)) - Bal as (stepD f a 0)
theorem bal_strip (a : Fin n) (as : List (Fin n)) (f : Profile n) :
    f 0 * Bal (a::as) f =
    diffB as f a + S (fun s => stepD f a s 0 * Bal as (stepD f a s)) := by sorry
theorem diff_sum (as : List (Fin n)) (f : Profile n) (a b : Fin n) :
    S (fun s => diffB as (stepD f a s) b) = diffB (a::as) f b := by sorry
theorem con_one (f : Profile n) (a : Fin n) :
    f 0 * Bal [a] f = diffB [] f a := by sorry
theorem con_two (f : Profile n) (a b : Fin n) :
    f 0 * Bal [a,b] f =
    diffB [b] f a + diffB [a] f b := by sorry
theorem con_three (f : Profile n) (a b c : Fin n) :
    f 0 * Bal [a,b,c] f =
    diffB [b,c] f a + diffB [a,c] f b + diffB [a,b] f c := by sorry
theorem con_four (f : Profile n) (a b c d : Fin n) :
    f 0 * Bal [a,b,c,d] f =
    diffB [b,c,d] f a + diffB [a,c,d] f b + diffB [a,b,d] f c + diffB [a,b,c] f d := by sorry
theorem inv_ne {a : Fin n} (ha : a ≠ 0) : inv a ≠ 0 := by sorry
theorem bal_in (as : List (Fin n)) (a b : Fin n) :
    Bal as (stepD (dif 0 a) b (inv b)) = Bal as (dif 0 (a+b)) := by sorry
theorem dif_at {a : Fin n} (h : a ≠ 0) : dif 0 a 0 = 1 := by sorry
theorem bal_one (x y e : Fin n) (he : e ≠ 0) (eq : y+e=x) :
    Bal [e] (dif x y) = 1 := by sorry
theorem out_lower (a b : Fin n) (ha : a ≠ 0) (hb : b ≠ 0) :
    stepD (dif 0 a) b 0 0 = 2 := by sorry
theorem bal_three (a b c : Fin n) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (eq : a+b+c=0) : Bal [b,c] (dif 0 a) = 2 := by sorry
omit [NeZero n] in
theorem switch_fin (a b c : Fin n) : a+(b+c)=b+(a+c) := by sorry
def squareD (a b c d : Fin n) : Profile n :=
  fun v => (hit (inv c) v + hit (inv d) v) - (hit a v + hit b v)
def meetsD (a b c d : Fin n) : Int :=
  if a+c=0 ∨ a+d=0 ∨ b+c=0 ∨ b+d=0 then 1 else 0
theorem oppositeD (a b : Fin n) : a+b=0 ↔ a=inv b := by sorry
theorem square_yes (a b c d e : Fin n) (s : a+b+c+d+e=0)
    (h : a+c=0 ∨ a+d=0 ∨ b+c=0 ∨ b+d=0) :
    ∃ x y, squareD a b c d = dif x y ∧ y+e=x := by sorry
theorem square_no (a b c d : Fin n) (h : ¬(a+c=0 ∨ a+d=0 ∨ b+c=0 ∨ b+d=0)) :
    0 < squareD a b c d (inv c) ∧ 0 < squareD a b c d (inv d) ∧
    (inv c=inv d → squareD a b c d (inv c)=2) := by sorry
theorem square_nil (a b c d : Fin n) (s : a+b+c+d=0) :
    Bal [] (squareD a b c d) = meetsD a b c d := by sorry
theorem square_one (a b c d e : Fin n) (he : e ≠ 0) (s : a+b+c+d+e=0) :
    Bal [e] (squareD a b c d) = meetsD a b c d := by sorry
theorem two_in (a b c d : Fin n) :
    stepD (stepD (stepD (dif 0 a) b 0) c (inv c)) d (inv d) = squareD a b c d := by sorry
theorem sub_nilD (x y : Int) : y=0 → x-y=x := by sorry
theorem diff_in (as : List (Fin n)) (a b c d : Fin n)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (l : as.length ≤ 1) :
    diffB as (stepD (stepD (dif 0 a) b 0) c (inv c)) d = Bal as (squareD a b c d) := by sorry
theorem two_out (as : List (Fin n)) (a b c : Fin n)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (l : as.length ≤ 2) :
    diffB as (stepD (dif 0 a) b 0) c = Bal as (stepD (stepD (dif 0 a) b 0) c (inv c)) := by sorry
theorem fork_pos (a b c : Fin n) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    stepD (stepD (dif 0 a) b 0) c (inv c) 0 = 1 := by sorry
theorem meet_sym (a b c d : Fin n) : meetsD a b c d = meetsD a b d c := by sorry
theorem fork_four (a b c d : Fin n) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (s : a+b+c+d=0) :
    Bal [c,d] (stepD (dif 0 a) b 0) = meetsD a b c d := by sorry
theorem fork_five (a b c d e : Fin n) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (he : e ≠ 0) (s : a+b+c+d+e=0) :
    Bal [c,d,e] (stepD (dif 0 a) b 0) = meetsD a b c d + meetsD a b c e + meetsD a b d e := by sorry
def opp (x y : Fin n) : Int := if x+y=0 then 1 else 0
theorem opp_sym (a b : Fin n) : opp a b = opp b a := by sorry
theorem balancing_pair (a b c d : Fin n) (eq : a+b+c+d=0) : a+b=0 ↔ c+d=0 := by sorry
theorem meet_four (a b c d : Fin n) (s : a+b+c+d=0) :
    meetsD a b c d = opp b c + opp b d - opp b c * opp b d := by sorry
theorem bal_flat (b : Fin n) (bs : List (Fin n)) :
    Bal (b::bs) (dif 0 0) = n * Bal bs (dif 0 b) := by sorry
theorem glue_four (a b c d : Fin n) (hc : c ≠ 0) (hd : d ≠ 0) (s : a+b+c+d=0) :
    Bal [c,d] (dif 0 (a+b)) = 2 + ((n:Int)-2) * opp c d := by sorry
def Q4 (n : Nat) (x y z : Int) := 6 + ((n:Int)-4)*(x+y+z) + x*y + x*z + y*z
theorem bal_four (a b c d : Fin n) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (s : a+b+c+d=0) :
    Bal [b,c,d] (dif 0 a) = Q4 n (opp b c) (opp b d) (opp c d) := by sorry
theorem opp_idem (a b : Fin n) : opp a b * opp a b = opp a b := by sorry
theorem disjointD (a b c d e : Fin n) (he : e ≠ 0) (s : a+b+c+d+e=0) :
    a+b=0 → c+d≠0 := by sorry
theorem opp_disjoint (a b c d e : Fin n) (he : e ≠ 0) (s : a+b+c+d+e=0) :
    opp a b * opp c d = 0 := by sorry
def Qcross (x y z w : Int) := x+y+z+w - x*y - x*z - y*w - z*w
theorem meet_five (a b c d e : Fin n) (he : e ≠ 0) (s : a+b+c+d+e=0) :
    meetsD a b c d = Qcross (opp a c) (opp a d) (opp b c) (opp b d) := by sorry
theorem glue_five (a b c d e : Fin n) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (s : a+b+c+d+e=0) :
    Bal [c,d,e] (dif 0 (a+b)) =
      (2*(n:Int)-6)*opp a b + Q4 n (opp c d) (opp c e) (opp d e) := by sorry
def Qbranch (n : Nat) (ab cd ce de ac ad ae bc bd be : Int) :=
  (2*(n:Int)-6)*ab + Q4 n cd ce de -
    (Qcross ac ad bc bd + Qcross ac ae bc be + Qcross ad ae bd be)
def scoreD (n : Nat) (p : Int) : Int := 24 + (2*(n:Int)-12)*p + p*(p-1)
theorem combine_five (n : Nat) (ab ac ad ae bc bd be cd ce de : Int)
    (sab : ab*ab=ab)
    (sac : ac*ac=ac)
    (sad : ad*ad=ad)
    (sae : ae*ae=ae)
    (sbc : bc*bc=bc)
    (sbd : bd*bd=bd)
    (sbe : be*be=be)
    (scd : cd*cd=cd)
    (sce : ce*ce=ce)
    (sde : de*de=de)
    (zabcd : ab*cd=0)
    (zabce : ab*ce=0)
    (zabde : ab*de=0)
    (zacbd : ac*bd=0)
    (zacbe : ac*be=0)
    (zacde : ac*de=0)
    (zadbc : ad*bc=0)
    (zadbe : ad*be=0)
    (zadce : ad*ce=0)
    (zaebc : ae*bc=0)
    (zaebd : ae*bd=0)
    (zaecd : ae*cd=0)
    (zbcde : bc*de=0)
    (zbdce : bd*ce=0)
    (zbecd : be*cd=0) :
    Qbranch n ab cd ce de ac ad ae bc bd be +
    Qbranch n ac bd be de ab ad ae bc cd ce +
    Qbranch n ad bc be ce ab ac ae bd cd de +
    Qbranch n ae bc bd cd ab ac ad be ce de =
      scoreD n (ab+ac+ad+ae+bc+bd+be+cd+ce+de) := by sorry
theorem branch_five (a b c d e : Fin n) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (s : a+b+c+d+e=0) :
    diffB [c,d,e] (dif 0 a) b = Qbranch n (opp a b) (opp c d) (opp c e) (opp d e)
      (opp a c) (opp a d) (opp a e) (opp b c) (opp b d) (opp b e) := by sorry
def P5 (a b c d e : Fin n) :=
  opp a b+opp a c+opp a d+opp a e+opp b c+opp b d+opp b e+opp c d+opp c e+opp d e
theorem bal_five (a b c d e : Fin n) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (s : a+b+c+d+e=0) :
    Bal [b,c,d,e] (dif 0 a) = scoreD n (P5 a b c d e) := by sorry
theorem flat_count (f : Profile n) (m : S f = 2*(n:Int)) :
    exactTwo f = Bal [] (D f) := by sorry
theorem cover_balance (as : List Nat) (f : Profile n)
    (m : S f + (as.sum:Int) = 2*(n:Int)+1) :
    placements as f = Bal (as.map (Fin.ofNat n) ++ [Fin.ofNat n (n-1)]) (D f) := by sorry
theorem mod_addD (a b : Nat) :
    Fin.ofNat n a + Fin.ofNat n b = Fin.ofNat n (a+b) := by sorry
theorem nzD {a : Nat} (h : 0<a ∧ a<n) : Fin.ofNat n a ≠ 0 := by sorry
theorem opp_nat (a b : Nat) (ha : 0<a ∧ a<n) (hb : 0<b ∧ b<n) :
    opp (Fin.ofNat n a) (Fin.ofNat n b) = if a+b=n then 1 else 0 := by sorry
theorem four_count (n : Nat) [NeZero n] (a b c d : Nat)
    (ha : 0<a ∧ a<n) (hb : 0<b ∧ b<n) (hc : 0<c ∧ c<n) (hd : 0<d ∧ d<n)
    (s : a+b+c+d=2*n+1) :
    placements [b,c,d] (arc (0:Fin n) a) = score n (pairs n a b c d) := by sorry
theorem four_extremes (n : Nat) [NeZero n] (a b c d : Nat)
    (ha : 0<a ∧ a<n) (hb : 0<b ∧ b<n) (hc : 0<c ∧ c<n) (hd : 0<d ∧ d<n)
    (s : a+b+c+d=2*n+1) :
    let p := pairs n a b c d
    let x := placements [b,c,d] (arc (0:Fin n) a)
    (n=3 → x=12 ∧ p=4) ∧ (n=4 → x=18 ∧ p=3) ∧
    (n=5 → (x=22 ∧ p=2) ∨ (x=24 ∧ p=3)) ∧
    (n=6 → (x=24 ∧ p=1) ∨ (x=26 ∧ p=2) ∨ (x=30 ∧ p=3)) ∧
    (7≤n → 24 ≤ x ∧ x ≤ 6*(n:Int)-6 ∧
      (x=24 ↔ p=0) ∧ (x=6*(n:Int)-6 ↔ p=3)) := by sorry
theorem four_witness (n : Nat) [NeZero n] :
    placements [2,2,2] (arc (0 : Fin 3) 1) = 12 ∧
    placements [2,3,4] (arc (0 : Fin 5) 2) = 22 ∧
    placements [3,3,5] (arc (0 : Fin 6) 2) = 24 ∧
    (4≤n → placements [2,n-1,n-1] (arc (0:Fin n) 1) = 6*(n:Int)-6) ∧
    (7≤n → placements [3,n-4,n-1] (arc (0:Fin n) 3) = 24) := by sorry
theorem balance_moves (t : Nat) (h : 3 ≤ t) [NeZero (2*t)] :
    placements [t,t,t+2] (arc (0:Fin (2*t)) (t-1)) <
      placements [t-1,t+1,t+2] (arc (0:Fin (2*t)) (t-1)) ∧
    placements [t,t+1,t+1] (arc (0:Fin (2*t)) (t-1)) <
      placements [t,t,t+1] (arc (0:Fin (2*t)) t) := by sorry
end Circle
namespace Circle
variable {n : Nat}
def bumpD (x : Fin n) (y : Profile n) : Profile n := fun v => y v + hit x v
def dropD (x : Fin n) (y : Profile n) : Profile n := fun v => y v - hit x v
def labels : Nat → (Profile n → Int) → Int
  | 0, H => H (fun _ => 0)
  | m+1, H => S fun x => labels m (fun y => H (bumpD x y))
def testHist (u v : Profile n) : Int :=
  if (List.finRange n).all (fun i => u i == v i) then 1 else 0
theorem test_iff (u v : Profile n) :
    testHist u v = (if (∀ i, u i=v i) then 1 else 0) := by sorry
def allocations (m : Nat) (u : Profile n) := labels m (testHist u)
def doubles (u : Profile n) := S (fun x => if u x=2 then 1 else 0)
theorem hit_sum (x : Fin n) : S (hit x) = 1 := by sorry
theorem labels_congr (m : Nat) (F G : Profile n → Int)
    (eq : ∀ y, (∀ x, 0 ≤ y x) → S y = m → F y = G y) :
    labels m F = labels m G := by sorry
theorem S_swap_any {k : Nat} (f : Fin n → Fin k → Int) :
    S (fun x => S (f x)) = S (fun y => S (fun x => f x y)) := by sorry
theorem labels_swap (m k : Nat) (F : Profile n → Fin k → Int) :
    labels m (fun y => S (F y)) = S (fun x => labels m (fun y => F y x)) := by sorry
theorem alloc_next (m : Nat) (u : Profile n) :
    allocations (m+1) u = S (fun x => allocations m (dropD x u)) := by sorry
theorem alloc_neg (m : Nat) (u : Profile n) (x : Fin n) (h : u x < 0) :
    allocations m u = 0 := by sorry
theorem double_change (u : Profile n) (x : Fin n) :
    doubles (dropD x u) = doubles u + (if u x=3 then 1 else 0) - (if u x=2 then 1 else 0) := by sorry
theorem double_nonneg (u : Profile n) : 0 ≤ doubles u := by sorry
theorem allocations_scaled (m : Nat) (u : Profile n) (hu : ∀ v, 0 ≤ u v ∧ u v ≤ 2)
    (mass_eq : S u = m) :
    (2:Int)^(doubles u).toNat * allocations m u = factorial m := by sorry
def sig (k : Nat) (f : Nat → Int) := tot (List.range k) f
theorem sig_zero (f : Nat → Int) : sig 0 f = 0 := by sorry
theorem sig_succ (k : Nat) (f : Nat → Int) :
    sig (k+1) f = sig k f + f k := by sorry
theorem sig_congr (k : Nat) (f g : Nat → Int) (h : ∀ i, i<k → f i=g i) : sig k f = sig k g := by sorry
theorem sig_const (k : Nat) (a : Int) : sig k (fun _ => a) = k*a := by sorry
theorem sig_plus (k : Nat) (f g : Nat → Int) :
    sig k (fun i => f i+g i) = sig k f + sig k g := by sorry
theorem sig_times (k : Nat) (a : Int) (f : Nat → Int) :
    sig k (fun i => a*f i) = a * sig k f := by sorry
theorem sig_fin (f : Profile n) (g : Nat → Int) (h : ∀ i, f i = g i.val) :
    S f = sig n g := by sorry
theorem sig_pick (k u : Nat) (hu : u < k) (f : Nat → Int) :
    sig k (fun v => (if v=u then 1 else 0)*f v) = f u := by sorry
theorem sig_unit (k u : Nat) (hu : u < k) :
    sig k (fun v => if v=u then 1 else 0) = 1 := by sorry
theorem sig_rect (k d : Nat) (f : Nat → Int) :
    sig (k*d) f = sig k (fun j => sig d (fun u => f (j*d+u))) := by sorry
theorem labels_sig (m k : Nat) (F : Profile n → Nat → Int) :
    labels m (fun y => sig k (F y)) = sig k (fun x => labels m (fun y => F y x)) := by sorry
variable [NeZero n]
def drift (b : Fin n) (y : Profile n) : Profile n :=
  fun i => y i-y (i+inv b)
def needD (b v : Fin n) : Profile n :=
  fun i => hit v i - hit (v+1) i - hit 0 i + hit (b+1) i
abbrev validD (b v : Fin n) (y : Profile n) := ∀ i, drift b y i = needD b v i
theorem short_hist (m : Nat) (b : Fin n) (f : Profile n) (as : List (Fin n)) :
    Bal (List.replicate m b ++ as) f =
      labels m (fun y => Bal as (fun v => f v + drift b y v)) := by sorry
theorem regular_bal (d m : Nat) (s : d+1+m*d=2*n+1) :
    placements (List.replicate m d) (arc (0:Fin n) (d+1)) =
      S (fun v => labels m (fun y => if validD (Fin.ofNat n d) v y then 1 else 0)) := by sorry
theorem mod_class (k d : Nat) (en : n=k*d) (i : Fin n) :
    (i+Fin.ofNat n d).val%d=i.val%d := by sorry
theorem position_multiple (k d : Nat) (en : n=k*d) (hd : 2≤d)
    (v : Fin n) (y : Profile n) (hv : validD (Fin.ofNat n d) v y) : v.val%d=0 := by sorry
def gridD (n d j u : Nat) [NeZero n] := Fin.ofNat n (j*d+u)
theorem grid_val (k d j u : Nat) (en : n=k*d) (hj : j<k) (hu : u<d) :
    (gridD n d j u).val=j*d+u := by sorry
theorem grid_repr (k d : Nat) (en : n=k*d) (hd : 0<d) (v : Fin n) :
    v.val/d<k ∧ v.val%d<d ∧ gridD n d (v.val/d) (v.val%d) = v := by sorry
theorem grid_eq (k d j u l w : Nat) (en : n=k*d) (hj : j<k) (hu : u<d)
    (hl : l<k) (hw : w<d) :
    gridD n d j u = gridD n d l w ↔ j=l ∧ u=w := by sorry
theorem grid_next (d j u : Nat) :
    gridD n d (j+1) u + inv (Fin.ofNat n d) = gridD n d j u := by sorry
theorem grid_wrap (k d u : Nat) (en : n=k*d) :
    gridD n d k u = gridD n d 0 u := by sorry
def rowD (t j u : Nat) : Int :=
  if j=0 then 0 else if u=(if j<t then 1 else 0) then 1 else 0
def extraD (k t : Nat) := if t=k then 0 else t
theorem need_grid (k d t j u : Nat) (en : n=k*d) (hk : 2≤k) (hd : 2≤d)
    (ht : 1≤t ∧ t≤k) (hj : j<k) (hu : u<d) :
    needD (Fin.ofNat n d) (gridD n d (extraD k t) 0) (gridD n d j u) =
    rowD t j u - rowD t (if j=0 then k-1 else j-1) u := by sorry
theorem solution_grid (k d t : Nat) (en : n=k*d) (hk : 2≤k) (hd : 2≤d)
    (ht : 1≤t ∧ t≤k) (y : Profile n) :
    validD (Fin.ofNat n d) (gridD n d (extraD k t) 0) y ↔
    ∀ j u, j<k → u<d → y (gridD n d j u)=y (gridD n d 0 u)+rowD t j u := by sorry
theorem grid_sum (k d : Nat) (en : n=k*d) (f : Profile n) :
    S f = sig k (fun j => sig d (fun u => f (gridD n d j u))) := by sorry
theorem grid_mass (k d t : Nat) (en : n=k*d) (hk : 2≤k) (hd : 2≤d)
    (y : Profile n) (p : ∀ j u, j<k → u<d → y (gridD n d j u)=y (gridD n d 0 u)+rowD t j u) :
    S y = k * sig d (fun u => y (gridD n d 0 u)) + ((k:Int)-1) := by sorry
def modelD (n d t z : Nat) : Profile n :=
  fun v => (if v.val%d=z then 1 else 0) + rowD t (v.val/d) (v.val%d)
theorem model_grid (k d t z j u : Nat) (en : n=k*d) (hj : j<k) (hu : u<d) :
    modelD n d t z (gridD n d j u) = (if u=z then 1 else 0)+rowD t j u := by sorry
theorem model_sol (k d t z : Nat) (en : n=k*d) (hk : 2≤k) :
    ∀ j u, j<k → u<d → modelD n d t z (gridD n d j u) =
      modelD n d t z (gridD n d 0 u)+rowD t j u := by sorry
theorem model_mass (k d t z : Nat) (en : n=k*d) (hk : 2≤k) (hd : 2≤d) (hz : z<d) :
    S (modelD n d t z) = ((2*k-1:Nat):Int) := by sorry
theorem model_unique (k d t z w : Nat) (en : n=k*d) (hk : 2≤k) (hz : z<d)
    (e : modelD n d t z = modelD n d t w) : z=w := by sorry
omit [NeZero n] in
theorem one_position (u : Profile n) (p : ∀ i, 0≤u i) (e : S u=1) :
    ∃ z, ∀ i, u i=hit z i := by sorry
theorem model_all (k d t : Nat) (en : n=k*d) (hk : 2≤k) (hd : 2≤d) (ht : 1≤t ∧ t≤k)
    (y : Profile n) (hy : ∀ i, 0≤y i) (m : S y=((2*k-1:Nat):Int))
    (p : validD (Fin.ofNat n d) (gridD n d (extraD k t) 0) y) :
    ∃ z, z<d ∧ modelD n d t z=y := by sorry
theorem model_partition (k d t : Nat) (en : n=k*d) (hk : 2≤k) (hd : 2≤d) (ht : 1≤t ∧ t≤k) :
    labels (2*k-1) (fun y : Profile n =>
      if validD (Fin.ofNat n d) (gridD n d (extraD k t) 0) y then 1 else 0) =
    sig d (fun z => allocations (2*k-1) (modelD n d t z)) := by sorry
omit [NeZero n] in
theorem sig_cycle (k : Nat) (f : Nat → Int) :
    sig k (fun j => f (extraD k (j+1))) = sig k f := by sorry
theorem regular_sum (k d : Nat) (en : n=k*d) (hk : 2≤k) (hd : 2≤d) :
    placements (List.replicate (2*k-1) d) (arc (0:Fin n) (d+1)) =
      sig k (fun j => sig d (fun z => allocations (2*k-1) (modelD n d (j+1) z))) := by sorry
def dupD (k t z : Nat) : Nat := if z=0 then k-t else if z=1 then t-1 else 0
omit [NeZero n] in
theorem row_count (k t z : Nat) (ht : 0<t) :
    sig k (fun j => rowD t j z) =
    (if z=0 then ((k-t:Nat):Int) else if z=1 then ((min k t-1:Nat):Int) else 0) := by sorry
theorem model_doubles (k d t z : Nat) (en : n=k*d) (_hd : 2≤d) (ht : 1≤t ∧ t≤k) (hz : z<d) :
    doubles (modelD n d t z) = dupD k t z := by sorry
theorem model_scaled (k d t z : Nat) (en : n=k*d) (hk : 2≤k) (hd : 2≤d)
    (ht : 1≤t ∧ t≤k) (hz : z<d) :
    (2:Int)^k * allocations (2*k-1) (modelD n d t z) =
      (2:Int)^(k-dupD k t z) * (factorial (2*k-1):Int) := by sorry
omit [NeZero n] in
theorem scaled_column (k d t : Nat) (hd : 2≤d) (ht : 1≤t ∧ t≤k) :
    sig d (fun z => (2:Int)^(k-dupD k t z)) =
    (2:Int)^t + 2^(k-(t-1)) + ((d:Int)-2)*2^k := by sorry
omit [NeZero n] in
theorem geo_forward (k : Nat) :
    sig k (fun j => (2:Int)^(j+1)) = 2*(2^k-1) := by sorry
omit [NeZero n] in
theorem geo_backward (k : Nat) :
    sig k (fun j => (2:Int)^(k-j)) = 2*(2^k-1) := by sorry
omit [NeZero n] in
theorem scaled_cols (k d j : Nat) (hd : 2≤d) (hj : j<k) (c : Int) :
    sig d (fun z => (2:Int)^(k-dupD k (j+1) z)*c) =
    c * (2^(j+1) + 2^(k-j) + ((d:Int)-2)*2^k) := by sorry
theorem regular_formula (k d : Nat) (en : n=k*d) (hk : 2≤k) (hd : 2≤d) :
    (2:Int)^k * placements (List.replicate (2*k-1) d) (arc (0:Fin n) (d+1)) =
      (factorial (2*k-1):Int) * (k*((d:Int)-2)*2^k+4*(2^k-1)) := by sorry
def shortIds (k : Nat) := List.range' 2 (2*k-1)
def idLength (n d x : Nat) := if x=0 then n-1 else if x=1 then d+1 else d
def idWeight (n d : Nat) (U : List Nat) := (U.map (idLength n d)).sum
theorem long_bounds (n k d : Nat) (en : n=k*d) (hk : 2≤k) (hd : 2≤d) (x : Nat) :
    d ≤ idLength n d x ∧ idLength n d x < n := by sorry
theorem nonempty_lower (n k d : Nat) (en : n=k*d) (hk : 2≤k) (hd : 2≤d)
    (U : List Nat) (ne : U ≠ []) : d ≤ idWeight n d U := by sorry
theorem perm_sumD (a b : List Nat) (p : a.Perm b) : a.sum = b.sum := by sorry
theorem no_partD (n k d : Nat) (en : n=k*d) (hk : 2≤k) (hd : 2≤d)
    (U : List Nat) (w : idWeight n d U=n) : 0 ∉ U := by sorry
theorem no_threeD (n k d : Nat) (en : n=k*d) (hk : 2≤k) (hd : 2≤d)
    (A B C : List Nat) (p : (A++B++C).Perm (0::1::shortIds k))
    (a : idWeight n d A=n) (b : idWeight n d B=n) : idWeight n d C ≠ n := by sorry
theorem singleton_budget (ps : List (List Nat)) (ne : ∀ u ∈ ps, u ≠ []) :
    ps.length ≤ ps.flatten.length ∧
    (ps.length = ps.flatten.length → ∀ u ∈ ps, u.length = 1) := by sorry
theorem last_shape (n k d j : Nat) (en : n=k*d) (hk : 2≤k) (hd : 2≤d)
    (H L : List Nat) (ps : List (List Nat)) (p : (H++L++ps.flatten).Perm (0::1::shortIds k))
    (ne : L ≠ []) (nep : ∀ u ∈ ps, u ≠ []) (e : ps.length=2*j)
    (h : idWeight n d H = idWeight n d L+n) :
    j+1 ≤ k ∧ (j+1=k → H.Perm [0,1] ∧ L.length=1 ∧ ∀ u ∈ ps, u.length=1) := by sorry
def mateList : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _+1, [] => []
  | j+1, x::xs => xs.flatMap fun y => (mateList j (xs.erase y)).map (fun l => x::y::l)
def mateNum : Nat → Nat
  | 0 => 1
  | j+1 => (2*j+1)*mateNum j
theorem mate_perm (j : Nat) (xs l : List Nat) (m : xs.length=2*j) (h : l ∈ mateList j xs) :
    l.Perm xs := by sorry
theorem mate_size (j : Nat) (xs : List Nat) (m : xs.length=2*j) :
    (mateList j xs).length = mateNum j := by sorry
theorem mate_nodup (j : Nat) (xs : List Nat) (nd : xs.Nodup) : (mateList j xs).Nodup := by sorry
def togetherD (a b : Nat) : List Nat → Prop
  | x::y::xs => (a=x ∧ b=y ∨ a=y ∧ b=x) ∨ togetherD a b xs
  | _ => False
def sameMate (u v : List Nat) := ∀ a b, togetherD a b u ↔ togetherD a b v
theorem extract_mate (j x : Nat) (l : List Nat) (e : l.length=2*j) (hx : x ∈ l) :
    ∃ y u, l.Perm (x::y::u) ∧ sameMate l (x::y::u) := by sorry
theorem mate_complete (j : Nat) (xs l : List Nat) (m : xs.length=2*j) (p : l.Perm xs) :
    ∃ v ∈ mateList j xs, sameMate l v := by sorry
theorem together_mem (x y : Nat) (xs : List Nat) (e : togetherD x y xs) :
    x ∈ xs ∧ y ∈ xs := by sorry
theorem mate_unique (j : Nat) (xs u v : List Nat) (m : xs.length=2*j) (q : xs.Nodup)
    (hu : u ∈ mateList j xs) (hv : v ∈ mateList j xs) (p : sameMate u v) : u=v := by sorry
theorem last_code (n k d : Nat) (en : n=k*d) (hk : 2≤k) (hd : 2≤d)
    (H L : List Nat) (ps : List (List Nat)) (p : (H++L++ps.flatten).Perm (0::1::shortIds k))
    (ne : L ≠ []) (nep : ∀ u ∈ ps, u ≠ []) (e : ps.length=2*(k-1))
    (h : idWeight n d H = idWeight n d L+n) :
    H.Perm [0,1] ∧ (∀ u ∈ ps, u.length=1) ∧ ∃ x ∈ shortIds k, L=[x] ∧
      ∃ v ∈ mateList (k-1) ((shortIds k).erase x), sameMate ps.flatten v := by sorry
theorem last_real (n k d : Nat) (en : n=k*d) (hk : 2≤k) (hd : 2≤d)
    (x : Nat) (hx : x ∈ shortIds k) (l : List Nat)
    (hl : l ∈ mateList (k-1) ((shortIds k).erase x)) :
    (0::1::x::l).Perm (0::1::shortIds k) ∧ l.length=2*(k-1) ∧
    idWeight n d [0,1] = idWeight n d [x]+n ∧ ∀ i ∈ l, idWeight n d [i]=d := by sorry
def Wlast (x : Nat) (l : List Nat) :=
  factorial [0,1].length * factorial [x].length * (l.map (fun i => factorial [i].length)).prod
theorem Wlast_two (x : Nat) (l : List Nat) : Wlast x l=2 := by sorry
def topSumD (k : Nat) := ((shortIds k).map fun x =>
  ((mateList (k-1) ((shortIds k).erase x)).map (Wlast x)).sum).sum
theorem top_weight (k : Nat) (hk : 2≤k) : topSumD k = (2*k-1)*(mateNum (k-1)*2) := by sorry
theorem mate_factor (j : Nat) : 2^j * factorial j * mateNum j = factorial (2*j) := by sorry
def lastTermD (k : Nat) : Int := (-1:Int)^k * factorial (k-1) * topSumD k
theorem last_term (k : Nat) (hk : 2≤k) :
    (2:Int)^(k-2) * lastTermD k = (-1:Int)^k * factorial (2*k-1) := by sorry
theorem last_nonzero (k : Nat) (hk : 2≤k) : lastTermD k ≠ 0 := by sorry
end Circle
