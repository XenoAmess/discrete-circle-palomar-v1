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
theorem comm (x y : Fin n) : x + y = y + x := by
  apply Fin.ext
  simp [Fin.val_add, Nat.add_comm]
omit [NeZero n] in
theorem assoc (x y z : Fin n) : x + y + z = x + (y + z) := by
  apply Fin.ext
  simp [Fin.val_add, Nat.add_assoc]
@[simp] theorem ai (x : Fin n) : x + inv x = 0 := by
  apply Fin.ext
  change (x.val + (n - x.val) % n) % n = 0
  rw [Nat.add_mod_mod, Nat.add_sub_of_le (Nat.le_of_lt x.isLt), Nat.mod_self]
@[simp] theorem cancel (x y : Fin n) : x + y + inv y = x := by
  rw [assoc, ai, Fin.add_zero]
@[simp] theorem cancel' (x y : Fin n) : x + inv y + y = x := by
  rw [assoc, comm (inv y), ai, Fin.add_zero]
theorem move (x y z : Fin n) : x + y = z ↔ x = z + inv y := by
  constructor
  · rintro rfl
    simp
  · rintro rfl
    simp
theorem plus_one (k : Nat) :
    Fin.ofNat n (k+1) = Fin.ofNat n k + 1 := by
  apply Fin.ext
  change (k+1)%n = (k%n + 1%n)%n
  rw [← Nat.add_mod]
def tot {α : Type} (xs : List α) (f : α → Int) := (xs.map f).sum
@[simp] theorem tn {α : Type} (f : α → Int) : tot [] f = 0 := rfl
@[simp] theorem tc {α : Type} (x : α) (xs : List α) (f : α → Int) :
    tot (x::xs) f = f x + tot xs f := by simp [tot]
def S (f : Fin n → Int) := tot (List.finRange n) f
omit [NeZero n] in
theorem sadd (f g : Profile n) :
    S (fun x => f x + g x) = S f + S g := by
  unfold S
  induction List.finRange n <;> simp_all <;> omega
omit [NeZero n] in
theorem smul (a : Int) (f : Profile n) :
    S (fun x => a * f x) = a * S f := by
  unfold S
  induction List.finRange n <;> simp_all [Int.mul_add]
omit [NeZero n] in
theorem ssub (f g : Profile n) :
    S (fun x => f x - g x) = S f - S g := by
  unfold S
  induction List.finRange n <;> simp_all <;> omega
omit [NeZero n] in
theorem scon (a : Int) : S (n:=n) (fun _ => a) = n * a := by
  have aux (l : List (Fin n)) : tot l (fun _ => a) = (l.length : Int) * a := by
    induction l <;> simp_all [Int.add_mul, Int.add_comm]
  simp [S, aux]
omit [NeZero n] in
theorem sum_swap (f : Fin n → Fin n → Int) :
    S (fun x => S (f x)) = S (fun y => S (fun x => f x y)) := by
  have aux (l : List (Fin n)) :
      tot l (fun x => S (f x)) = S (fun y => tot l (fun x => f x y)) := by
    induction l with
    | nil => simp [scon]
    | cons x xs ih => simp only [tc, sadd, ih]
  exact aux _
omit [NeZero n] in
theorem pick (v : Fin n) (f : Profile n) :
    S (fun x => hit x v * f x) = f v := by
  have aux (l : List (Fin n)) (h : l.Nodup) :
      tot l (fun x => hit x v * f x) = if v ∈ l then f v else 0 := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨a,b⟩ := List.nodup_cons.mp h
      by_cases e : x = v
      · subst x
        rw [tc, ih b]
        simp [hit, a]
      · rw [tc, ih b]
        simp [hit, e, Ne.symm e]
  simpa [S, List.mem_finRange] using aux _ (List.nodup_finRange n)
theorem shift (t : Fin n) (f : Profile n) :
    S (fun x => f (x+t)) = S f := by
  let h (x y : Fin n) := hit y (x+t) * f y
  have a (y : Fin n) : S (fun x => h x y) = f y := by
    have e (x : Fin n) : hit y (x+t) = hit x (y+inv t) := by
      simp only [hit, eq_comm (a:=y) (b:=x+t), move x t y]
    simp only [h, e]
    exact pick _ (fun _ => f y)
  have b (x : Fin n) : S (h x) = f (x+t) := pick _ _
  simpa only [a,b] using sum_swap h
def D (f : Profile n) (x : Fin n) := f x - f (x + inv 1)
theorem darc (s : Fin n) (k : Nat) (x : Fin n) :
    D (arc s k) x = hit s x - hit (s + Fin.ofNat n k) x := by
  induction k with
  | zero => simp [D,arc]
  | succ k ih =>
    have e (y : Fin n) : hit y (x + inv 1) = hit (y+1) x := by
      simp only [hit, move y 1 x]
    unfold D at *
    simp only [arc, e, plus_one, ← assoc]
    omega
theorem mass (s : Fin n) (k : Nat) : S (arc s k) = k := by
  induction k with
  | zero => simp [arc, scon]
  | succ k ih =>
    have a (t : Fin n) : S (hit t) = 1 := by
      have e : hit t = fun x => hit x t * 1 := by
        funext x
        simp [hit, eq_comm]
      rw [e]
      exact pick t (fun _ => 1)
    rw [arc, sadd, ih, a]
    simp
theorem flat (f : Profile n) (h : ∀ v, D f v = 0) (x t : Fin n) : f (x+t) = f x := by
  have aux (k : Nat) : f (x + Fin.ofNat n k) = f x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [plus_one, ← assoc]
      have e := h (x + Fin.ofNat n k + 1)
      rw [D, cancel, ih] at e
      omega
  have e : Fin.ofNat n t.val = t := Fin.ext (Nat.mod_eq_of_lt t.isLt)
  simpa only [e] using aux t.val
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
    put (put f a s) b t = put (put f b t) a s := by
  funext x
  unfold put
  omega
theorem dput (f : Profile n) (a : Tile) (s v : Fin n) :
    D (put f a s) v = D f v + sign a * (hit s v - hit s (v + inv (Fin.ofNat n (len a)))) := by
  cases a with
  | some k =>
    have h := darc s k v
    rw [D] at h
    simp only [hit, move s (Fin.ofNat n k) v] at h
    simp only [D, put, tile, sign, len, Int.one_mul, hit]
    omega
  | none =>
    have e : Fin.ofNat n 1 = 1 := rfl
    simp only [D, put, tile, sign, len, e, Int.neg_mul, Int.one_mul]
    omega
def rot (t : Fin n) (f : Profile n) : Profile n := fun x => f (x+t)
theorem rot_put (t : Fin n) (f : Profile n) (a : Tile) (s : Fin n) :
    rot t (put f a (s+t)) = put (rot t f) a s := by
  have eh (x y : Fin n) : hit (x+t) (y+t) = hit x y := by
    simp only [hit, move x t (y+t), cancel]
  funext x
  simp only [rot, put]
  cases a with
  | none => simp only [tile, eh]
  | some k =>
    have e : arc (s+t) k (x+t) = arc s k x := by
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [arc, ih]
        rw [assoc, comm t, ← assoc, eh]
    rw [tile, tile, e]
def exactTwo (f : Profile n) : Int :=
  if (List.finRange n).all (fun x => f x == 2) then 1 else 0
omit [NeZero n] in
theorem two_spec (f : Profile n) :
    exactTwo f = if (∀ x, f x = 2) then 1 else 0 := by
  simp [exactTwo, List.all_eq_true, List.mem_finRange]
theorem two_rot (f : Profile n) (t : Fin n) : exactTwo (rot t f) = exactTwo f := by
  have e : (∀ x, rot t f x = 2) ↔ (∀ x, f x = 2) := by
    constructor
    · intro h x
      simpa [rot] using h (x + inv t)
    · exact fun h x => h (x+t)
  simp only [two_spec, e]
def C : List Tile → Profile n → Int
  | [], f => exactTwo f
  | a::as, f => S (fun s => C as (put f a s))
theorem C_rot (as : List Tile) (f : Profile n) (t : Fin n) :
    C as (rot t f) = C as f := by
  induction as generalizing f with
  | nil => exact two_rot f t
  | cons a as ih =>
    rw [C,C, ← shift t (fun s => C as (put f a s))]
    simp only [← rot_put, ih]
theorem C_flat (a : Tile) (as : List Tile) (f : Profile n)
    (h : ∀ v, D f v = 0) : C (a::as) f = n * C as (put f a 0) := by
  have e (t : Fin n) : C as (put f a t) = C as (put f a 0) := by
    have hf : rot t f = f := funext fun x => flat f h x t
    have q := C_rot as (put f a (0+t)) t
    rwa [rot_put, hf, comm 0 t, Fin.add_zero, eq_comm] at q
  rw [C]
  simp only [e, scon]
def omitSum : List Tile → (Tile → List Tile → Int) → Int
  | [], _ => 0
  | a::as, F => F a as + omitSum as (fun b bs => F b (a::bs))
omit [NeZero n] in
theorem omit_exchange (as : List Tile) (F : Fin n → Tile → List Tile → Int) :
    S (fun s => omitSum as (F s)) = omitSum as (fun a bs => S (fun s => F s a bs)) := by
  induction as generalizing F with
  | nil => simp [omitSum,scon]
  | cons a as ih =>
    simp only [omitSum, sadd]
    rw [ih (fun s b bs => F s b (a::bs))]
abbrev Counter (n : Nat) := List Tile → Profile n → Int
def term (K : Counter n) (v : Fin n) (f : Profile n) (a : Tile) (bs : List Tile) :=
  sign a * (K bs (put f a (v + inv (Fin.ofNat n (len a)))) - K bs (put f a v))
theorem sum_term (v : Fin n) (f : Profile n) (a b : Tile) (bs : List Tile) :
    S (fun s => term C v (put f a s) b bs) = term C v f b (a::bs) := by
  simp only [term, put_comm f a, smul, ssub, C]
theorem strip (v : Fin n) (f : Profile n) (a : Tile) (as : List Tile) :
    S (fun s => D (put f a s) v * C as (put f a s)) =
      D f v * C (a::as) f - term C v f a as := by
  simp only [dput, Int.add_mul, Int.mul_assoc, Int.sub_mul, sadd, smul, ssub, pick, C, term]
  rw [Int.mul_sub,Int.mul_sub]
  omega
theorem conservation (as : List Tile) (f : Profile n) (v : Fin n) :
    D f v * C as f = omitSum as (term C v f) := by
  induction as generalizing f with
  | nil =>
    simp only [C, two_spec, omitSum]
    split
    · rename_i h
      simp [D,h]
    · simp
  | cons a as ih =>
    have e := strip v f a as
    simp only [ih, omit_exchange, sum_term] at e
    rw [omitSum]
    omega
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
    omitSum as F = omitSum as G := by
  induction as generalizing F G with
  | nil => rfl
  | cons a as ih =>
    rw [omitSum,omitSum,h a as rfl]
    congr 1
    apply ih
    intro b bs hbs
    apply h
    simp [hbs]
theorem solve_correct (k : Nat) (as : List Tile) (f : Profile n) (h : as.length ≤ k) :
    solve k as f = C as f := by
  induction k generalizing as f with
  | zero =>
    have : as = [] := by simpa using h
    subst as
    rfl
  | succ k ih =>
    cases as with
    | nil => rfl
    | cons a as =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at h
      rw [solve]
      cases hp : pivot f with
      | none =>
        have hf : ∀ v, D f v = 0 := by
          simpa [pivot, List.find?_eq_none, List.mem_finRange] using hp
        simp only [ih as _ h, C_flat a as f hf]
      | some v =>
        have hv : D f v ≠ 0 := by
          simpa using List.find?_some (show (List.finRange n).find? (fun y => D f y != 0) = some v from hp)
        have he : omitSum (a::as) (term (solve k) v f) = omitSum (a::as) (term C v f) := by
          apply omit_congr
          intro b bs hb
          have le : bs.length ≤ k := by simp at hb; omega
          simp only [term, ih bs _ le]
        simp only [he, ← conservation, Int.mul_ediv_cancel_left _ hv]
def covered (f : Profile n) : Int :=
  if (List.finRange n).all (fun x => 2 ≤ f x) then 1 else 0
omit [NeZero n] in
theorem covered_spec (f : Profile n) :
    covered f = if (∀ x, 2 ≤ f x) then 1 else 0 := by
  simp [covered, List.all_eq_true, List.mem_finRange]
omit [NeZero n] in
theorem vanishes (g : Profile n) (h : ∀ x, 0 ≤ g x) (z : S g = 0) (x : Fin n) : g x = 0 := by
  have pos (l : List (Fin n)) : 0 ≤ tot l g := by
    induction l with
    | nil => simp
    | cons a l ih => rw [tc]; exact Int.add_nonneg (h a) ih
  have aux (l : List (Fin n)) (hl : x ∈ l) : g x ≤ tot l g := by
    induction l with
    | nil => simp at hl
    | cons a l ih =>
      rw [tc]
      rcases List.mem_cons.mp hl with e | e
      · rw [e]
        have := pos l
        omega
      · have := h a
        have := ih e
        omega
  have hx : g x ≤ S g := aux _ (List.mem_finRange x)
  have := h x
  omega
theorem excess (f : Profile n) (m : S f = 2 * (n : Int) + 1)
    (h : ∀ x, 2 ≤ f x) (s : Fin n) :
    exactTwo (put f none s) = f s - 2 := by
  rw [two_spec]
  by_cases e : f s = 2
  · have no : ¬ ∀ y, put f none s y = 2 := by
      intro a
      have := a s
      simp [put,tile,hit,e] at this
    simp [no,e]
  · let g : Profile n := fun x => (f x - 2) - hit s x
    have hg (x : Fin n) : 0 ≤ g x := by
      have := h x
      simp only [g, hit]
      split <;> subst_vars <;> omega
    have hs : S (hit s) = 1 := by
      have a : hit s = fun x => hit x s * 1 := by funext x; simp [hit, eq_comm]
      rw [a]
      exact pick s (fun _ => 1)
    have hz : S g = 0 := by
      unfold g
      rw [ssub, ssub, m, scon, hs]
      omega
    have he (x : Fin n) : put f none s x = 2 := by
      have := vanishes g hg hz x
      unfold g at this
      simp only [put,tile]
      omega
    have hs' := he s
    simp [put,tile,hit] at hs'
    rw [ite_eq_left he]
    omega
theorem completion (f : Profile n) (m : S f = 2 * (n : Int) + 1) :
    C [none] f = covered f := by
  rw [C, covered_spec]
  simp only [C]
  split
  · rename_i h
    simp only [excess f m h, ssub, scon, m]
    omega
  · rename_i h
    have bad (s : Fin n) : exactTwo (put f none s) = 0 := by
      rw [two_spec, ite_eq_right]
      intro e
      apply h
      intro x
      have := e x
      simp only [put,tile,hit] at this
      split at this <;> omega
    simp [bad,scon]
def placements : List Nat → Profile n → Int
  | [], f => covered f
  | a::as, f => S (fun s => placements as (fun x => f x + arc s a x))
def augment (ls : List Nat) := ls.map some ++ [none]
theorem reduce_cover (ls : List Nat) (f : Profile n)
    (m : S f + (ls.sum : Int) = 2 * (n : Int) + 1) :
    C (augment ls) f = placements ls f := by
  induction ls generalizing f with
  | nil =>
    simp at m
    exact completion f m
  | cons a as ih =>
    simp only [augment, List.map_cons, List.cons_append, C, placements]
    congr 1
    funext s
    apply ih
    change S (fun x => f x + arc s a x) + _ = _
    rw [sadd, mass]
    simp only [List.sum_cons, Int.natCast_add] at m
    omega
def count (n : Nat) [NeZero n] (a : Nat) (ls : List Nat) : Int :=
  solve (ls.length+1) (augment ls) (arc (0 : Fin n) a)
theorem exact_count (n : Nat) [NeZero n] (a : Nat) (ls : List Nat)
    (h : a + ls.sum = 2*n + 1) :
    count n a ls = placements ls (arc (0 : Fin n) a) := by
  unfold count
  rw [solve_correct _ _ _ (by simp [augment])]
  apply reduce_cover
  rw [mass]
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem overlap : placements [2,4,4] (arc (0 : Fin 5) 1) = 24 := by
  rw [← exact_count _ _ _ (by decide)]
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem units : placements [1,1,1,1] (arc (0 : Fin 2) 1) = 10 := by
  rw [← exact_count _ _ _ (by decide)]
  decide +kernel
theorem all_starts (n : Nat) [NeZero n] (a : Nat) (ls : List Nat)
    (h : a + ls.sum = 2*n + 1) :
    placements (a::ls) (fun _ : Fin n => 0) = (n : Int) * count n a ls := by
  rw [← reduce_cover _ _ (by simp only [scon, List.sum_cons]; omega)]
  change C (some a :: augment ls) (fun _ : Fin n => 0) = _
  rw [C_flat _ _ _ (fun _ => by simp [D])]
  unfold count
  rw [solve_correct _ _ _ (by simp [augment])]
  have he : put (fun _ : Fin n => 0) (some a) 0 = arc 0 a := by
    funext x
    simp [put,tile]
  rw [he]
theorem full_walk (s : Fin n) (x : Fin n) : arc s n x = 1 := by
  have h (v : Fin n) : D (arc s n) v = 0 := by simp [darc]
  have hf : arc s n = fun _ => arc s n x := by
    funext y
    have a := flat (arc s n) h x (inv x + y)
    rwa [← assoc, ai, comm 0, Fin.add_zero] at a
  have m := mass s n
  conv at m => lhs; arg 1; rw [hf]
  rw [scon] at m
  have z : (n : Int) ≠ 0 := by exact_mod_cast NeZero.ne n
  have b := congrArg (fun t : Int => t / n) m
  simpa only [Int.mul_ediv_cancel_left _ z, Int.ediv_self z] using b
theorem complement (s x : Fin n) : arc (s+1) (n-1) x = 1 - hit s x := by
  have hn := NeZero.ne n
  have h : (n-1)+1 = n := by omega
  have e : (1 : Fin n) + Fin.ofNat n (n-1) = 0 := by
    rw [comm, ← plus_one, h]
    exact Fin.ext (Nat.mod_self _)
  have a : arc (s+1) ((n-1)+1) x = 1 := by rw [h, full_walk]
  rw [arc, assoc, e, Fin.add_zero] at a
  change arc (s+1) (n-1) x + hit s x = 1 at a
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem higher : placements [2,2,2,2,3] (arc (0 : Fin 6) 2) = 420 := by
  rw [← exact_count _ _ _ (by decide)]
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem three_groups : placements [2,4,4,6] (arc (0 : Fin 8) 1) = 144 := by
  rw [← exact_count _ _ _ (by decide)]
  decide +kernel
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
    (a : Tile) (s : Fin n) : (j.add a s).valid (put f a s) := by
  constructor
  · intro x
    simp only [add, dput, h.1, hit, move s (Fin.ofNat n (len a)) x]
  · intro x hx
    simp only [add, List.mem_cons, not_or] at hx
    simp [add, h.2 x hx.2.2, hit, Ne.symm hx.1, Ne.symm hx.2.1]
theorem Jumps.no_jump {j : Jumps n} {f : Profile n} (h : j.valid f)
    (p : j.find = none) (v : Fin n) : D f v = 0 := by
  rw [← h.1]
  by_cases hv : v ∈ j.sites
  · simpa using List.find?_eq_none.mp p v hv
  · exact h.2 _ hv
theorem Jumps.nonzero {j : Jumps n} {f : Profile n} (h : j.valid f) (v : Fin n)
    (p : j.find = some v) : D f v ≠ 0 := by
  rw [← h.1]
  simpa using List.find?_some (show j.sites.find? (fun y => j.value y != 0) = some v from p)
def remaining (ls : List Tile) :=
  tot ls (fun a => sign a * (len a : Int))
theorem mass_put (f : Profile n) (a : Tile) (s : Fin n) :
    S (put f a s) = S f + sign a * (len a : Int) := by
  change S (fun x => f x + tile s a x) = _
  rw [sadd]
  cases a with
  | some k => simp only [tile, sign, len, mass, Int.one_mul]
  | none =>
    have e : tile s none = fun x => (-1:Int) * arc s 1 x := by
      funext x
      simp [tile,arc]
    rw [e, smul, mass]
    rfl
theorem omit_mass (ls : List Tile) (F G : Tile → List Tile → Int)
    (h : ∀ a bs, bs.length + 1 = ls.length →
      remaining bs + sign a * (len a : Int) = remaining ls → F a bs = G a bs) :
    omitSum ls F = omitSum ls G := by
  induction ls generalizing F G with
  | nil => rfl
  | cons a ls ih =>
    rw [omitSum,omitSum,h a ls rfl (by simp [remaining,Int.add_comm])]
    congr 1
    apply ih
    intro b bs hb hm
    apply h
    · simp [hb]
    · simp only [remaining,tc] at hm ⊢
      omega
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
    (collect ls F).answer = omitSum ls (fun a bs => (F a bs).answer) := by
  induction ls generalizing F with
  | nil => rfl
  | cons a ls ih => simp only [collect,omitSum,ih]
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
    (m : S f + remaining [] = 2 * (n : Int)) : (leaf j).answer = C [] f := by
  rw [C,two_spec]
  cases p : j.find with
  | none =>
    have e (x : Fin n) : f x = 2 := by
      have hf : f = fun _ => f x := by
        funext y
        have a := flat f (Jumps.no_jump h p) x (inv x + y)
        rwa [← assoc, ai, comm 0, Fin.add_zero] at a
      conv at m => lhs; lhs; arg 1; rw [hf]
      simp only [scon, remaining, tn, Int.add_zero] at m
      apply Int.eq_of_mul_eq_mul_left (a:=(n:Int)) (by exact_mod_cast NeZero.ne n)
      rwa [Int.mul_comm (n:Int) 2]
    simp [leaf,p,e]
  | some v =>
    have neq : ¬ ∀ x, f x = 2 := by
      intro a
      apply Jumps.nonzero h v p
      simp [D,a]
    simp [leaf,p,neq]
theorem run_correct (k : Nat) (ls : List Tile) (j : Jumps n) (f : Profile n)
    (hj : j.valid f) (m : S f + remaining ls = 2 * (n : Int)) (hk : ls.length ≤ k) :
    (run k ls j).answer = C ls f := by
  induction k generalizing ls j f with
  | zero =>
    have : ls = [] := by simpa using hk
    subst ls
    exact leaf_correct j f hj m
  | succ k ih =>
    cases ls with
    | nil => exact leaf_correct j f hj m
    | cons a as =>
      simp at hk
      rw [run]
      cases p : j.find with
      | none =>
        have h : S (put f a 0) + remaining as = 2 * (n : Int) := by
          simp only [mass_put,remaining,tc] at m ⊢
          omega
        simp only [ih _ _ _ (Jumps.extend hj a 0) h hk, C_flat a as f (Jumps.no_jump hj p)]
      | some v =>
        have he : (collect (a::as) (children (run k) v j)).answer =
            omitSum (a::as) (term C v f) := by
          rw [collect_sum]
          apply omit_mass
          intro b bs hb hm
          have h (s : Fin n) : S (put f b s) + remaining bs = 2 * (n : Int) := by
            rw [mass_put]
            omega
          have le : bs.length ≤ k := by simp at hb; omega
          have it (s : Fin n) := ih bs _ _ (Jumps.extend hj b s) (h s) le
          simp only [children, term, it]
        simp only [he, hj.1, ← conservation, Int.mul_ediv_cancel_left _ (Jumps.nonzero hj v p)]
theorem rem_aug (ls : List Nat) : remaining (augment ls) = (ls.sum : Int) - 1 := by
  induction ls with
  | nil => decide
  | cons a as ih =>
    simp only [remaining,augment,List.map_cons,List.cons_append,tc,sign,len,
               Int.one_mul,List.sum_cons, Int.natCast_add] at ih ⊢
    omega
def fast (n : Nat) [NeZero n] (a : Nat) (ls : List Nat) :=
  let j : Jumps n := ⟨[],fun _ => 0⟩
  run (ls.length+1) (augment ls) (j.add (some a) 0)
theorem fast_correct (n : Nat) [NeZero n] (a : Nat) (ls : List Nat)
    (h : a + ls.sum = 2*n+1) :
    (fast n a ls).answer = placements ls (arc (0 : Fin n) a) := by
  have m : S (arc (0 : Fin n) a) + (ls.sum : Int) = 2*(n:Int)+1 := by rw [mass]; omega
  rw [← reduce_cover _ _ m]
  unfold fast
  apply run_correct
  · have e : put (fun _ : Fin n => 0) (some a) 0 = arc 0 a := by
      funext x
      simp [put,tile]
    rw [← e]
    apply Jumps.extend
    simp [Jumps.valid,D]
  · rw [rem_aug]; omega
  · simp [augment]
def leavesMax : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*(leavesMax k+leavesMax k)
def nodesMax : Nat → Nat
  | 0 => 1
  | k+1 => 1+(k+1)*(nodesMax k+nodesMax k)
def factorial : Nat → Nat
  | 0 => 1
  | k+1 => (k+1) * factorial k
theorem full_leaves (k : Nat) : leavesMax k = 2^k * factorial k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [leavesMax, ih, ← Nat.two_mul, factorial, Nat.pow_succ]
    ac_rfl
theorem collect_bound (ls : List Tile) (F : Tile → List Tile → Stats)
    (l m : Nat) (h : ∀ a bs, bs.length+1 = ls.length →
      (F a bs).leaves ≤ l ∧ (F a bs).nodes ≤ m) :
    (collect ls F).leaves ≤ ls.length*l ∧ (collect ls F).nodes ≤ ls.length*m := by
  induction ls generalizing F with
  | nil => simp [collect]
  | cons a as ih =>
    have ht := ih (fun b bs => F b (a::bs)) (fun b bs e => h b _ (by simp [e]))
    have hh := h a as rfl
    simp only [collect,List.length_cons,Nat.succ_mul]
    omega
theorem run_size (k : Nat) (ls : List Tile) (j : Jumps n) (he : ls.length = k) :
    (run k ls j).leaves ≤ leavesMax k ∧ (run k ls j).nodes ≤ nodesMax k := by
  induction k generalizing ls j with
  | zero => simp [run,leaf,leavesMax,nodesMax]
  | succ k ih =>
    cases ls with
    | nil => simp at he
    | cons a as =>
      simp at he
      rw [run, leavesMax, nodesMax]
      cases p : j.find with
      | none =>
        have e := ih as (j.add a 0) he
        simp only [Nat.succ_mul]
        omega
      | some v =>
        have e := collect_bound (a::as) (children (run k) v j)
          (leavesMax k+leavesMax k) (nodesMax k+nodesMax k) (by
            intro b bs h
            simp [he] at h
            have u := ih bs (j.add b (v + inv (Fin.ofNat n (len b)))) h
            have w := ih bs (j.add b v) h
            simp only [children]
            omega)
        simp only [List.length_cons, he] at e
        exact ⟨e.1, Nat.add_le_add_left e.2 1⟩
theorem fast_size (n : Nat) [NeZero n] (a : Nat) (ls : List Nat) :
    (fast n a ls).leaves ≤ 2^(ls.length+1) * factorial (ls.length+1) ∧
    (fast n a ls).nodes ≤ nodesMax (ls.length+1) := by
  rw [← full_leaves]
  exact run_size _ (augment ls) _ (by simp [augment])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem trillion :
    placements [500000000000,500000000000,500000000001]
      (arc (0 : Fin 1000000000000) 500000000000) = 5999999999994 := by
  rw [← fast_correct _ _ _ (by decide)]
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem opposite_signs :
    let f := arc (0 : Fin 4) 3
    term C 0 f (some 1) [some 3,some 2,none] = 5 ∧
    term C 0 f none [some 3,some 2,some 1] = 4 ∧
    placements [3,2,1] f = 18 := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
theorem reversal :
    placements [2,4,5] (arc (0 : Fin 6) 2) = 26 ∧
    placements [3,3,5] (arc (0 : Fin 6) 2) = 24 ∧
    placements [3,4,4] (arc (0 : Fin 6) 2) = 26 ∧
    placements [3,3,4] (arc (0 : Fin 6) 3) = 30 := by
  refine ⟨?_,?_,?_,?_⟩ <;> rw [← fast_correct _ _ _ (by decide)] <;> decide +kernel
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
    pairs (2*t) t t t (t+1) = 3 := by
  unfold pairs
  grind
set_option maxHeartbeats 3000000 in
theorem pair_range (n a b c d : Nat)
    (ha : 0 < a ∧ a < n) (hb : 0 < b ∧ b < n)
    (hc : 0 < c ∧ c < n) (hd : 0 < d ∧ d < n)
    (h : a + b + c + d = 2*n+1) :
    let p := pairs n a b c d
    (n=3 ∧ p=4) ∨ (n=4 ∧ p=3) ∨ (n=5 ∧ 2≤p ∧ p≤3) ∨
    (n=6 ∧ 1≤p ∧ p≤3) ∨ (7≤n ∧ p≤3) := by
  simp only [pairs]
  grind (branches := 10000)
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
      (x=24 ↔ p=0) ∧ (x=6*(n:Int)-6 ↔ p=3)) := by
  have e := pair_range n a b c d ha hb hc hd h
  generalize pairs n a b c d = p at e ⊢
  have eq : p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 := by omega
  rcases eq with rfl|rfl|rfl|rfl|rfl <;> simp [score,Int.sub_mul] <;> omega
theorem score_witness (n : Nat) :
    (4 ≤ n → pairs n 1 2 (n-1) (n-1) = 3) ∧
    (7 ≤ n → pairs n 3 3 (n-4) (n-1) = 0) ∧
    pairs 5 2 2 3 4 = 2 ∧ pairs 6 2 3 3 5 = 1 := by
  unfold pairs
  grind
theorem score_moves (t : Nat) (h : 3 ≤ t) :
    score (2*t) (pairs (2*t) (t-1) t t (t+2)) <
      score (2*t) (pairs (2*t) (t-1) (t-1) (t+1) (t+2)) ∧
    score (2*t) (pairs (2*t) (t-1) t (t+1) (t+1)) <
      score (2*t) (pairs (2*t) t t t (t+1)) := by
  obtain ⟨h1,h2,h3,h4⟩ := pair_moves t h
  rw [h1,h2,h3,h4]
  simp [score, Int.sub_mul]
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem unit_transfer :
    placements [699,400,602] (arc (0 : Fin 1000) 300) = 24 ∧
    placements [700,400,601] (arc (0 : Fin 1000) 300) = 2012 ∧
    placements [13,8,14] (arc (0 : Fin 20) 6) = 52 ∧
    placements [14,8,13] (arc (0 : Fin 20) 6) = 52 := by
  refine ⟨?_,?_,?_,?_⟩ <;> rw [← fast_correct _ _ _ (by decide)] <;> decide +kernel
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
    ticks a v = ticks b v := by
  unfold ticks
  induction h <;> simp_all only [tc] <;> omega
omit [NeZero n] in
theorem ticks_pos (a : List (Fin n)) (v : Fin n) : 0 ≤ ticks a v := by
  unfold ticks
  induction a with
  | nil => simp
  | cons x a ih => rw [tc]; apply Int.add_nonneg _ ih; unfold hit; split <;> omega
omit [NeZero n] in
theorem ticks_missing (a : List (Fin n)) (v : Fin n) (h : v ∉ a) : ticks a v = 0 := by
  unfold ticks
  induction a with
  | nil => simp
  | cons x a ih =>
    simp only [List.mem_cons,not_or] at h
    rw [tc,ih h.2]
    simp [hit,Ne.symm h.1]
theorem visits_mass (w : Walks n) : S (visits w) = span w := by
  induction w with
  | nil => simp [visits,span,scon]
  | cons p w ih =>
    obtain ⟨x,k⟩ := p
    rw [visits,sadd,mass,ih]
    simp [span]
theorem visits_nonneg (w : Walks n) (v : Fin n) : 0 ≤ visits w v := by
  induction w with
  | nil => simp [visits]
  | cons p w ih =>
    obtain ⟨x,k⟩ := p
    rw [visits]
    apply Int.add_nonneg _ ih
    clear ih
    induction k with
    | zero => simp [arc]
    | succ k ih => simp only [arc,hit]; split <;> omega
theorem visits_flow (w : Walks n) (v : Fin n) :
    D (visits w) v = ticks (w.map Prod.fst) v - ticks (ends w) v := by
  induction w with
  | nil => simp [D,visits,ticks,ends]
  | cons p w ih =>
    obtain ⟨x,k⟩ := p
    have e := darc x k v
    simp only [D,visits,ticks,ends,List.map_cons,tc] at *
    omega
theorem same_flow (f g : Profile n) (m : S f = S g)
    (d : ∀ v, D f v = D g v) : f = g := by
  let h := fun v => f v - g v
  have dh (v) : D h v = 0 := by
    have := d v
    unfold D at *
    unfold h
    omega
  funext x
  have he : h = fun _ => h x := by
    funext y
    have e := flat h dh x (inv x + y)
    simpa [← assoc] using e
  have hs : S h = 0 := by unfold h; rw [ssub,m]; omega
  rw [he,scon,Int.mul_eq_zero] at hs
  have hn : (n : Int) ≠ 0 := by exact_mod_cast NeZero.ne n
  have := hs.resolve_left hn
  unfold h at this
  omega
theorem reach (f : Profile n) (x : Fin n) (a b : List (Fin n))
    (d : ∀ v, D f v = ticks (x::a) v - ticks b v)
    (k fuel : Nat) (m : S f = (k : Int) + fuel)
    (ok : ∀ v, arc x k v ≤ f v) :
    ∃ j : Nat, x + Fin.ofNat n j ∈ b ∧ ∀ v, arc x j v ≤ f v := by
  induction fuel generalizing k with
  | _ =>
    by_cases h : x + Fin.ofNat n k ∈ b
    · exact ⟨k,h,ok⟩
    let y := x + Fin.ofNat n k
    have e := d y
    rw [ticks_missing b y h] at e
    have p := ticks_pos a y
    have g := darc x k y
    change D (arc x k) y = hit x y - hit y y at g
    have t : hit y y = 1 := by simp [hit]
    have o := ok (y + inv 1)
    simp only [ticks,tc,D] at e g p
    have lt : arc x k y < f y := by omega
    first
    | have z := vanishes (fun v => f v - arc x k v)
        (fun v => Int.sub_nonneg.mpr (ok v)) (by rw [ssub,m,mass]; omega) y
      omega
    | rename_i l ih
      apply ih (k+1) (by omega)
      intro v
      rw [arc]
      by_cases hv : y = v
      · subst v
        change arc x k y + hit y y ≤ f y
        omega
      · have := ok v
        change arc x k v + hit y v ≤ f v
        simp [hit,hv,this]
theorem decompose (a b : List (Fin n)) (f : Profile n)
    (d : ∀ v, D f v = ticks a v - ticks b v)
    (h : ∀ v, 0 ≤ f v) (m : S f < n) (len : a.length = b.length) :
    ∃ w : Walks n, w.map Prod.fst = a ∧ (ends w).Perm b ∧ visits w = f := by
  induction a generalizing b f with
  | nil =>
    have be : b = [] := List.length_eq_zero_iff.mp len.symm
    subst b
    simp only [ticks,tn,Int.sub_self] at d
    refine ⟨[],rfl,List.Perm.refl _,?_⟩
    funext x
    have he : f = fun _ => f x := by
      funext y
      simpa [← assoc] using flat f d x (inv x+y)
    rw [he,scon] at m
    have := h x
    change 0 = f x
    by_cases bad : 0 = f x
    · exact bad
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ f x by omega)
      (show (0:Int) ≤ n by omega)
    omega
  | cons x a ih =>
    have pos : 0 ≤ S f := by
      unfold S
      induction List.finRange n with
      | nil => simp
      | cons v l h' => rw [tc]; exact Int.add_nonneg (h v) h'
    obtain ⟨k,hk,ok⟩ := reach f x a b d 0 (S f).toNat (by omega) (by simpa [arc])
    let y := x + Fin.ofNat n k
    have pb : b.Perm (y::b.erase y) := List.perm_cons_erase hk
    let g := fun v => f v - arc x k v
    have dg (v) : D g v = ticks a v - ticks (b.erase y) v := by
      have e := d v
      rw [ticks_perm pb v] at e
      have z := darc x k v
      simp only [ticks,tc,D,g,y] at *
      omega
    have l := pb.length_eq
    simp only [List.length_cons] at l len
    obtain ⟨w,u,t,p⟩ := ih (b.erase y) g dg (fun v => Int.sub_nonneg.mpr (ok v))
      (by unfold g; rw [ssub,mass]; omega) (by omega)
    refine ⟨(x,k)::w, by simp [u], (t.cons y).trans pb.symm, ?_⟩
    funext v
    simp only [visits,p,g]
    omega
theorem slack_matching (w : Walks n) (s : Nat) (m : span w = 2*n+s) (hs : s < n) :
    (∀ v, 2 ≤ visits w v) ↔
    ∃ g : Walks n, g.map Prod.fst = w.map Prod.fst ∧ (ends g).Perm (ends w) ∧ span g = s := by
  let f := fun v => visits w v - 2
  have mf : S f = s := by unfold f; rw [ssub,visits_mass,scon]; omega
  have df (v) : D f v = ticks (w.map Prod.fst) v - ticks (ends w) v := by
    have := visits_flow w v
    unfold D at *
    unfold f
    omega
  constructor
  · intro h
    obtain ⟨g,p,q,e⟩ := decompose _ _ f df (fun v => Int.sub_nonneg.mpr (h v))
      (by omega) (by simp [ends])
    refine ⟨g,p,q,?_⟩
    have := visits_mass g
    rw [e,mf] at this
    omega
  · rintro ⟨g,p,q,t⟩ v
    have e : f = visits g := same_flow _ _ (by rw [visits_mass,mf,t]) (fun x => by
      rw [df,visits_flow,p,ticks_perm q])
    have z := visits_nonneg g v
    rw [← e] at z
    unfold f at z
    omega
theorem exchange_contact (x y : Fin n) (i j a b : Nat)
    (h : x + Fin.ofNat n i = y + Fin.ofNat n j) :
    let old : Walks n := [(x,i+a),(y,j+b)]
    let alt : Walks n := [(x,i+b),(y,j+a)]
    span old = span alt ∧ (ends old).Perm (ends alt) ∧ visits old = visits alt := by
  have step (u v : Nat) : Fin.ofNat n (u+v) = Fin.ofNat n u + Fin.ofNat n v := by
    apply Fin.ext
    exact Nat.add_mod u v n
  intro old alt
  have m : span old = span alt := by simp [old,alt,span]; omega
  have p : (ends old).Perm (ends alt) := by
    simp only [old,alt,ends,List.map_cons,List.map_nil,step,← assoc,h]
    exact List.Perm.swap _ _ _
  refine ⟨m,p,same_flow _ _ (by rw [visits_mass,visits_mass,m]) ?_⟩
  intro v
  rw [visits_flow,visits_flow,ticks_perm p]
  rfl
def multiplicity (xs : List Nat) := (xs.map Nat.succ).prod
theorem few_choices (xs : List Nat) (h : xs.sum ≤ 1) :
    multiplicity xs = xs.sum+1 := by
  induction xs with
  | nil => simp [multiplicity]
  | cons x xs ih =>
    rw [List.sum_cons] at h
    have e := ih (by omega)
    change (xs.map Nat.succ).prod = _ at e
    simp only [multiplicity,List.map_cons,List.prod_cons,List.sum_cons,e]
    rcases Nat.eq_zero_or_pos x with hx|hx
    · simp [hx]
    · have : xs.sum = 0 := by omega
      simp [this]
theorem contact_bound (xs : List Nat) :
    2*(multiplicity xs-1) ≤ multiplicity xs * xs.sum ∧
    (2*(multiplicity xs-1) = multiplicity xs * xs.sum ↔ xs.sum ≤ 1) := by
  by_cases e : xs.sum ≤ 1
  · rw [few_choices xs e]
    have h : xs.sum = 0 ∨ xs.sum = 1 := by omega
    rcases h with h|h <;> simp [h]
  · have p : 0 < multiplicity xs := by
      clear e
      induction xs with
      | nil => simp [multiplicity]
      | cons x xs ih => exact Nat.mul_pos (Nat.succ_pos x) ih
    have g := Nat.mul_le_mul_left (multiplicity xs) (show 2 ≤ xs.sum by omega)
    omega
theorem block_budget (n s : Nat) (h : 0 < n) (xs : List Nat)
    (positive : ∀ x ∈ xs, 0 < x) (mass_eq : xs.sum = 2*n+s)
    (feasible : (xs.map (fun x => x % n)).sum = s) :
    (xs.map (fun x => x / n)).sum = 2 ∧ xs.length ≤ 2+s := by
  have e (ys : List Nat) : ys.sum =
      (ys.map (fun x => x % n)).sum + n*(ys.map (fun x => x / n)).sum := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons,List.sum_cons,Nat.mul_add]
      have := Nat.mod_add_div y n
      omega
  have eq : (xs.map (fun x => x / n)).sum = 2 := by
    apply Nat.eq_of_mul_eq_mul_left h
    have := e xs
    omega
  have l (ys : List Nat) (p : ∀ x ∈ ys, 0 < x) :
      ys.length ≤ (ys.map (fun x => x / n)).sum + (ys.map (fun x => x % n)).sum := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have a := p y (by simp)
      have b := ih (fun x hx => p x (by simp [hx]))
      have c : 0 < y/n ∨ 0 < y%n := by
        by_cases d : y/n = 0
        · have z := Nat.mod_add_div y n
          rw [d,Nat.mul_zero] at z
          omega
        · exact Or.inl (Nat.pos_of_ne_zero d)
      have nn := Nat.zero_le (y/n)
      have nr := Nat.zero_le (y%n)
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  exact ⟨eq,by have := l xs positive; omega⟩
def smallResidue (n s w : Nat) :=
  w ≤ s ∨ (n ≤ w ∧ w ≤ n+s) ∨ (2*n ≤ w ∧ w ≤ 2*n+s)
theorem residue_intervals (n s w : Nat) (hs : s < n) (hw : w ≤ 2*n+s) :
    w%n ≤ s ↔ smallResidue n s w := by
  unfold smallResidue
  by_cases h : w<n
  · rw [Nat.mod_eq_of_lt h]
    omega
  rw [Nat.mod_eq_sub_mod (by omega)]
  by_cases h' : w-n<n
  · rw [Nat.mod_eq_of_lt h']
    omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega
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
    (smallResidue n s (a+d) ↔ u=0 ∧ s+1=t) := by
  simp only [smallResidue]
  omega
theorem placements_rot (ls : List Nat) (f : Profile n) (t : Fin n) :
    placements ls (rot t f) = placements ls f := by
  induction ls generalizing f with
  | nil =>
    have e : (∀ x, 2 ≤ rot t f x) ↔ (∀ x, 2 ≤ f x) := by
      constructor
      · intro h x
        simpa [rot] using h (x + inv t)
      · exact fun h x => h (x+t)
    simp only [placements,covered_spec,e]
  | cons a ls ih =>
    change S (fun s => placements ls (put (rot t f) (some a) s)) =
      S (fun s => placements ls (put f (some a) s))
    rw [← shift t (fun s => placements ls (put f (some a) s))]
    simp only [← rot_put, ih]
theorem any_total (a : Nat) (ls : List Nat) :
    placements (a::ls) (fun _ : Fin n => 0) =
    (n:Int)*placements ls (arc 0 a : Profile n) := by
  have e (t : Fin n) :
      placements ls (put (fun _ => 0) (some a) t) =
      placements ls (arc (0 : Fin n) a) := by
    have q := placements_rot ls (put (fun _ => 0) (some a) (0+t)) t
    rw [rot_put,comm 0 t,Fin.add_zero] at q
    rw [← q]
    congr 1
    funext x
    simp [put,rot,tile]
  change S (fun t : Fin n => placements ls (put (fun _ => 0) (some a) t)) = _
  simp only [e,scon]
end Circle
namespace Circle
abbrev Block := List Nat
abbrev Blocks := List Block
def cuts : Block → List (Block × Block)
  | [] => [([],[])]
  | x::xs => (cuts xs).map (fun p => (x::p.1,p.2)) ++
              (cuts xs).map (fun p => (p.1,x::p.2))
def sigma {α : Type} (l : List α) (g : α → Nat) := (l.map g).sum
theorem cuts_size (xs : Block) : (cuts xs).length = 2^xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [cuts,ih,Nat.pow_succ]; omega
theorem split_data (xs : Block) (p : Block × Block) (hp : p ∈ cuts xs) :
    p.1.sum + p.2.sum = xs.sum ∧ p.1.length + p.2.length = xs.length := by
  induction xs generalizing p with
  | nil => simp [cuts] at hp; subst p; simp
  | cons x xs ih =>
    simp only [cuts,List.mem_append,List.mem_map] at hp
    rcases hp with ⟨q,h,rfl⟩|⟨q,h,rfl⟩ <;>
      have := ih q h <;> simp only [List.sum_cons,List.length_cons] <;> omega
theorem sigma_mul {α : Type} (xs : List α) (f : α → Nat) (c : Nat) :
    sigma xs (fun x => c*f x) = c*sigma xs f := by
  induction xs <;> simp_all [sigma,Nat.mul_add]
theorem choices_all (xs : Block) :
    sigma (cuts xs) (fun p => (cuts p.1).length) = 3^xs.length := by
  have e (ys : Block) : sigma (cuts ys) (fun p => 2^p.1.length) = 3^ys.length := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      have t := sigma_mul (cuts ys) (fun p => 2^p.1.length) 2
      simp only [sigma,cuts,List.map_append,List.sum_append,List.map_map,
        Function.comp_def,List.length_cons,Nat.pow_succ,Nat.mul_comm _ 2] at *
      omega
  simp only [cuts_size,e]
def partitions : Nat → Block → List Blocks
  | _, [] => [[]]
  | 0, _::_ => []
  | k+1, x::xs =>
    (cuts xs).flatMap fun p => (partitions k p.2).map ((x::p.1) :: ·)
def res (n : Nat) (a : Block) := a.sum % n
theorem parts_data (n k : Nat) (xs : Block) (bs : Blocks)
    (h : bs ∈ partitions k xs) :
    sigma bs List.length = xs.length ∧ sigma bs (res n) % n = res n xs := by
  induction k generalizing xs bs with
  | zero =>
    cases xs with
    | nil => simp [partitions] at h; subst bs; simp [sigma,res]
    | cons => simp [partitions] at h
  | succ k ih =>
    cases xs with
    | nil => simp [partitions] at h; subst bs; simp [sigma,res]
    | cons x xs =>
      simp only [partitions,List.mem_flatMap,List.mem_map] at h
      obtain ⟨p,hp,ys,hy,rfl⟩ := h
      obtain ⟨hl,hr⟩ := ih p.2 ys hy
      obtain ⟨hs,he⟩ := split_data xs p hp
      constructor
      · simp only [sigma,List.map_cons,List.sum_cons,List.length_cons] at *
        omega
      · change (res n (x::p.1) + sigma ys (res n)) % n = _
        rw [← Nat.add_mod_mod, hr]
        unfold res
        rw [Nat.mod_add_mod,Nat.add_mod_mod,List.sum_cons,List.sum_cons,Nat.add_assoc,hs]
theorem feasible_step (n : Nat) (_hn : 0<n) (a : Block) (v s t : Nat)
    (h : v%n = t) (hs : s<n) :
    res n a + v = s ↔ res n a + t = s ∧ v=t := by
  constructor
  · intro e
    rw [Nat.mod_eq_of_lt (show v<n by omega)] at h
    omega
  · omega
def interaction (n : Nat) (a b : Block) : Nat :=
  (a.length+res n a)*b.length+a.length*res n b
def pairSum (n : Nat) : Blocks → Nat
  | [] => 0
  | a::bs => sigma bs (interaction n a) + pairSum n bs
def crossWeight (n : Nat) (a v : Block) : Nat :=
  (a.length+res n a)*v.length+a.length*res n v
theorem cross_sum (n : Nat) (a : Block) (ys : Blocks) :
    sigma ys (interaction n a) =
      (a.length+res n a)*sigma ys List.length+a.length*sigma ys (res n) := by
  induction ys with
  | nil => simp [sigma]
  | cons b ys ih =>
    unfold sigma at *
    rw [List.map_cons,List.sum_cons,ih]
    simp only [interaction,List.map_cons,List.sum_cons,Nat.mul_add]
    omega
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
    liftBlock n w s a v (directPair n w (res n v) bs) := by
  obtain ⟨hl,hr⟩ := parts_data n k v bs hb
  have test := feasible_step n hn a _ s _ hr hs
  have weight : blockMass n w (a::bs) = n*w a*blockMass n w bs := by
    simp only [blockMass,List.length_cons,List.map_cons,List.prod_cons,Nat.pow_succ]
    ac_rfl
  have e : sigma (a::bs) (res n) = res n a + sigma bs (res n) := by simp [sigma]
  simp only [directPair,liftBlock,e,test,weight]
  by_cases p : res n a + res n v = s
  · by_cases q : sigma bs (res n) = res n v
    · simp only [p,q,and_self,ite_true,bump,pairSum,cross_sum,hl,crossWeight]
      simp only [Nat.mul_add,Nat.add_mul]
      apply Prod.ext
      · rfl
      · dsimp
        ac_rfl
    · simp [p,q,bump]
  · simp [p]
def plusPair (x y : Nat × Nat) := (x.1+y.1,x.2+y.2)
def sumPairs {α : Type} (l : List α) (f : α → Nat × Nat) :=
  (sigma l fun x => (f x).1, sigma l fun x => (f x).2)
theorem pair_cons {α : Type} (x : α) (l : List α) (f : α → Nat × Nat) :
    sumPairs (x::l) f = plusPair (f x) (sumPairs l f) := by
  simp [sumPairs,sigma,plusPair]
theorem pair_map {α β : Type} (l : List α) (g : α → β) (f : β → Nat × Nat) :
    sumPairs (l.map g) f = sumPairs l (fun a => f (g a)) := by
  simp [sumPairs,sigma,Function.comp_def]
theorem pair_flat {α β : Type} (l : List α) (g : α → List β) (f : β → Nat × Nat) :
    sumPairs (l.flatMap g) f = sumPairs l (fun a => sumPairs (g a) f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,pair_cons,← ih]
    simp [sumPairs,plusPair,sigma]
theorem pair_congr {α : Type} (l : List α) (f g : α → Nat × Nat)
    (h : ∀ x ∈ l, f x = g x) : sumPairs l f = sumPairs l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [pair_cons,pair_cons,h a (by simp),ih (fun x hx => h x (by simp [hx]))]
theorem lift_sum (n : Nat) (w : Block → Nat) (s : Nat) (a v : Block)
    (ys : List Blocks) (f : Blocks → Nat × Nat) :
    sumPairs ys (fun bs => liftBlock n w s a v (f bs)) =
    liftBlock n w s a v (sumPairs ys f) := by
  induction ys with
  | nil => simp [sumPairs,sigma,liftBlock,bump]
  | cons y ys ih =>
    rw [pair_cons,ih,pair_cons]
    unfold liftBlock
    split
    · simp only [plusPair,bump,Nat.mul_add]; congr 1; ac_rfl
    · rfl
def partDP (n : Nat) (w : Block → Nat) : Nat → Block → Nat × Nat
  | _, [] => (1,0)
  | 0, _::_ => (0,0)
  | k+1, x::xs => sumPairs (cuts xs) (fun p =>
      liftBlock n w (res n (x::xs)) (x::p.1) p.2 (partDP n w k p.2))
theorem dp_exact (n : Nat) (hn : 0<n) (w : Block → Nat) (k : Nat) (xs : Block) :
    partDP n w k xs =
    sumPairs (partitions k xs) (directPair n w (res n xs)) := by
  induction k generalizing xs with
  | zero =>
    cases xs <;> simp [partDP,partitions,directPair,sumPairs,sigma,res,blockMass,pairSum]
  | succ k ih =>
    cases xs with
    | nil => simp [partDP,partitions,directPair,sumPairs,sigma,res,blockMass,pairSum]
    | cons x xs =>
      rw [partDP,partitions,pair_flat]
      apply pair_congr
      intro p _
      rw [ih,pair_map,← lift_sum]
      apply pair_congr
      intro b hb
      exact (direct_step n hn w _ (Nat.mod_lt _ hn) _ _ k _ hb).symm
theorem flat_eq {α β : Type} (l : List α) (f g : α → List β)
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.flatMap_cons,h a (by simp),ih (fun x hx => h x (by simp [hx]))]
theorem partitions_stable (xs : Block) (k : Nat) (h : xs.length ≤ k) :
    partitions k xs = partitions xs.length xs := by
  have stable (i j : Nat) (ys : Block) (u : ys.length ≤ i) (v : ys.length ≤ j) :
      partitions i ys = partitions j ys := by
    induction i generalizing j ys with
    | zero =>
      have := List.length_eq_zero_iff.mp (show ys.length=0 by omega)
      subst ys
      cases j <;> rfl
    | succ i ih =>
      cases ys with
      | nil => cases j <;> rfl
      | cons y ys =>
        simp only [List.length_cons] at u v
        cases j with
        | zero => omega
        | succ j =>
          rw [partitions,partitions]
          apply flat_eq
          intro p hp
          have e := (split_data ys p hp).2
          rw [ih j p.2 (by omega) (by omega)]
  exact stable k _ xs h (by omega)
def unscaled (n : Nat) (w : Block → Nat) (s : Nat) (bs : Blocks) : Nat × Nat :=
  if sigma bs (res n) = s then
    (n^(bs.length-1)*(bs.map w).prod,
     n^(bs.length-2)*(bs.map w).prod * pairSum n bs)
  else (0,0)
theorem scale_blocks (n : Nat) (w : Block → Nat) (s : Nat) (bs : Blocks)
    (h : bs ≠ []) :
    directPair n w s bs =
    let r := unscaled n w s bs
    (n*r.1,n^2*r.2) := by
  unfold directPair unscaled
  split
  · simp only [blockMass]
    cases bs with
    | nil => exact False.elim (h rfl)
    | cons a bs =>
      cases bs with
      | nil => simp [pairSum,sigma]
      | cons b bs =>
        simp only [List.length_cons,Nat.succ_sub_one,
                   Nat.pow_succ,Nat.pow_zero]
        apply Prod.ext <;> dsimp <;> ac_rfl
  · simp
theorem scale_sum (n : Nat) (w : Block → Nat) (s : Nat) (L : List Blocks)
    (h : ∀ bs ∈ L, bs ≠ []) :
    sumPairs L (directPair n w s) =
    let r := sumPairs L (unscaled n w s)
    (n*r.1,n^2*r.2) := by
  induction L with
  | nil => simp [sumPairs,sigma]
  | cons a L ih =>
    simp only [pair_cons,plusPair,scale_blocks n w s a (h a (by simp)),
      ih (fun b hb => h b (by simp [hb])),Nat.mul_add]
theorem partition_bounds_dp (n : Nat) (hn : 0<n) (w : Block → Nat) (xs : Block)
    (h : xs ≠ []) :
    let r := sumPairs (partitions xs.length xs) (unscaled n w (res n xs))
    partDP n w xs.length xs = (n*r.1,n^2*r.2) := by
  rw [dp_exact n hn]
  apply scale_sum
  intro bs hb hnil
  have u := (parts_data n xs.length xs bs hb).1
  subst bs
  exact h (List.length_eq_zero_iff.mp u.symm)
def firstChoices : Block → Nat
  | [] => 0
  | _::xs => (cuts xs).length
theorem first_bound (xs : Block) :
    sigma (cuts xs) (fun p => firstChoices p.1) ≤ 3^xs.length := by
  rw [← choices_all]
  have b (x : Block) : firstChoices x ≤ (cuts x).length := by
    cases x with
    | nil => simp [firstChoices]
    | cons x xs => rw [firstChoices,cuts_size,cuts_size,List.length_cons,Nat.pow_succ]; omega
  generalize cuts xs = l
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    simp only [sigma,List.map_cons,List.sum_cons] at *
    exact Nat.add_le_add (b a.1) ih
theorem pair_kernel (n : Nat) (a b : Block) :
    interaction n a b =
    a.length*b.length + b.length*res n a + a.length*res n b := by
  simp only [interaction,Nat.add_mul,Nat.mul_comm (res n a)]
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
    cuts xs = (allMasks xs.length).map (splitMask xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [cuts,ih,List.length_cons,allMasks,List.map_append,List.map_map]
    rfl
theorem mask_members (m : Nat) (l : List Bool) : l ∈ allMasks m ↔ l.length = m := by
  induction m generalizing l with
  | zero => simp [allMasks]
  | succ m ih =>
    cases l with
    | nil => simp [allMasks]
    | cons b l => cases b <;> simp [allMasks,ih]
theorem mask_nodup (m : Nat) : (allMasks m).Nodup := by
  induction m with
  | zero => simp [allMasks]
  | succ m ih =>
    simp only [allMasks,List.nodup_append]
    refine ⟨ih.map (true::·) (by intro x y h e; exact h (List.cons.inj e).2),
      ih.map (false::·) (by intro x y h e; exact h (List.cons.inj e).2),?_⟩
    simp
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
    traceWalk t h x (u++v) y ↔ ∃ z, traceWalk t h x u z ∧ traceWalk t h z v y := by
  induction u generalizing x with
  | nil => simp [traceWalk]
  | cons a u ih =>
    simp only [List.cons_append,traceWalk,ih]
    constructor
    · rintro ⟨e,z,f,g⟩
      exact ⟨z,⟨e,f⟩,g⟩
    · rintro ⟨z,⟨e,f⟩,g⟩
      exact ⟨e,z,f,g⟩
theorem gain_append (d : E → Fin n) (u v : List E) :
    gainSum d (u++v) = gainSum d u + gainSum d v := by
  induction u <;> simp_all [gainSum,assoc]
omit [NeZero n] in
theorem split_repeat (t : E → V) (es : List E) (h : ¬(es.map t).Nodup) :
    ∃ a b c u v, es=a++u::(b++v::c) ∧ t u=t v := by
  classical
  induction es with
  | nil => simp at h
  | cons x xs ih =>
    by_cases p : t x ∈ xs.map t
    · obtain ⟨y,hy,he⟩ := List.mem_map.mp p
      obtain ⟨b,c,hbc⟩ := List.append_of_mem hy
      exact ⟨[],b,c,x,y,by simp [hbc],he.symm⟩
    · have q : ¬ (xs.map t).Nodup := fun e => h (List.nodup_cons.mpr ⟨p,e⟩)
      obtain ⟨a,b,c,u,v,h1,h2⟩ := ih q
      exact ⟨x::a,b,c,u,v,by simp [h1],h2⟩
theorem closed_zero (t h : E → V) (d : E → Fin n) (test : simpleTest t h d)
    (w : List E) (x : V) (hw : traceWalk t h x w x) : gainSum d w = 0 := by
  classical
  suffices ∀ k (v : List E) (z : V), v.length ≤ k → traceWalk t h z v z → gainSum d v = 0 from
    this w.length w x (by omega) hw
  intro k
  induction k with
  | zero =>
    intro v z l _
    have : v=[] := List.length_eq_zero_iff.mp (by omega)
    rw [this,gainSum]
  | succ k ih =>
    intro v z l p
    by_cases e : (v.map t).Nodup
    · exact test z v p e
    obtain ⟨a,b,c,u,o,hv,ho⟩ := split_repeat t v e
    subst v
    obtain ⟨r,ha,hb⟩ := (trace_join t h _ _ a _).mp p
    obtain ⟨s,hc,hd⟩ := (trace_join t h _ _ (u::b) (o::c)).mp hb
    have he : r = s := by
      rw [traceWalk] at hc hd
      exact hc.1.trans (ho.trans hd.1.symm)
    subst s
    simp only [List.length_append,List.length_cons] at l
    have zero := ih (u::b) r (by simp; omega) hc
    have rest := ih (a++o::c) z (by simp; omega)
      ((trace_join t h _ _ _ _).mpr ⟨r,ha,hd⟩)
    change gainSum d (a++((u::b)++o::c)) = 0
    rw [gain_append,gain_append,zero,Fin.zero_add,← gain_append,rest]
theorem propagate (t h : E → V) (d : E → Fin n) (f : V → Fin n)
    (hf : respects t h d f) (x y : V) (w : List E) (hw : traceWalk t h x w y) :
    f y = f x + gainSum d w := by
  induction w generalizing x with
  | nil =>
    have e : x=y := hw
    simp [e,gainSum]
  | cons a w ih =>
    rw [traceWalk] at hw
    rw [ih _ hw.2,hf a,hw.1,gainSum,assoc]
theorem consistent_cycles (t h : E → V) (d : E → Fin n)
    (conn : pathsExist t h) (root : V) :
    simpleTest t h d ↔ ∀ p : Fin n, ∃ f : V → Fin n,
      (respects t h d f ∧ f root=p) ∧
      ∀ g : V → Fin n, respects t h d g → g root=p → g=f := by
  constructor
  · intro test p
    let path := fun x => Classical.choose (conn root x)
    have valid (x) : traceWalk t h root (path x) x := Classical.choose_spec (conn root x)
    have unique (x : V) (u : List E) (q : traceWalk t h root u x) :
        gainSum d u = gainSum d (path x) := by
      obtain ⟨v,hv⟩ := conn x root
      have a := closed_zero t h d test (u++v) root
        ((trace_join _ _ _ _ _ _).mpr ⟨x,q,hv⟩)
      have b := closed_zero t h d test (path x++v) root
        ((trace_join _ _ _ _ _ _).mpr ⟨x,valid x,hv⟩)
      rw [gain_append] at a b
      rw [(move _ _ _).mp a,(move _ _ _).mp b]
    refine ⟨fun x => p + gainSum d (path x), ⟨?_,?_⟩,?_⟩
    · intro e
      have a := unique (h e) (path (t e)++[e])
        ((trace_join _ _ _ _ _ _).mpr ⟨t e,valid _,by simp [traceWalk]⟩)
      rw [gain_append] at a
      simp only [← a,gainSum,Fin.add_zero,assoc]
    · dsimp only
      rw [closed_zero t h d test _ root (valid root),Fin.add_zero]
    · intro g eg r
      funext x
      rw [propagate t h d g eg root x _ (valid x),r]
  · intro good x w hw _
    obtain ⟨f,⟨hf,_⟩,_⟩ := good 0
    have e := propagate t h d f hf x x w hw
    rw [comm] at e
    exact ((move _ _ _).mp e.symm).trans (ai _)
def flux (t h : E → V) (xs : List E) (f : V → Int) :=
  tot xs (fun e => f (t e)-f (h e))
def balanced (t h : E → V) (xs : List E) := ∀ f, flux t h xs f = 0
def joined (t h : E → V) (xs : List E) :=
  ∀ P : V → Prop, (∀ e ∈ xs, P (t e) ↔ P (h e)) → ∀ x y, P x → P y
theorem flux_perm (t h : E → V) (a b : List E) (p : a.Perm b) (f : V → Int) :
    flux t h a f = flux t h b f := by
  unfold flux
  induction p <;> simp_all only [tc] <;> omega
theorem flux_append (t h : E → V) (a b : List E) (f : V → Int) :
    flux t h (a++b) f = flux t h a f + flux t h b f := by
  simp [flux,tot]
theorem flux_trace (t h : E → V) (a : List E) (f : V → Int)
    (x y : V) (w : traceWalk t h x a y) :
    flux t h a f = f x - f y := by
  induction a generalizing x with
  | nil => simp [flux,show x=y from w]
  | cons e es ih =>
    rw [traceWalk] at w
    have q := ih _ w.2
    simp only [flux,tc,w.1] at q ⊢
    omega
theorem flux_closed (t h : E → V) (xs : List E) (P : V → Prop)
    (cl : ∀ e ∈ xs, P (t e) → P (h e))
    (b : balanced t h xs) : ∀ e ∈ xs, P (t e) ↔ P (h e) := by
  classical
  let f : V → Int := fun v => if P v then 1 else 0
  have le (ys : List E) (a : ∀ e ∈ ys, P (t e) → P (h e)) :
      flux t h ys f ≤ 0 := by
    induction ys with
    | nil => simp [flux]
    | cons e es ih =>
      have l := ih fun u hu => a u (by simp [hu])
      have p := a e (by simp)
      change f (t e)-f (h e)+flux t h es f ≤ 0
      by_cases k : P (t e)
      · simpa [f,k,p k] using l
      · simp only [f,k,ite_false] at *
        split <;> omega
  intro e he
  refine ⟨cl e he,?_⟩
  intro r
  by_cases k : P (t e)
  · exact k
  obtain ⟨u,v,hv⟩ := List.append_of_mem he
  subst xs
  have p : (u++e::v).Perm (e::(u++v)) := List.perm_middle
  have l := le (u++v) (fun i hi => cl i (p.mem_iff.mpr (by simp [hi])))
  have z := b f
  rw [flux_perm t h _ _ p] at z
  change f (t e)-f (h e)+flux t h (u++v) f = 0 at z
  simp only [f,k,r,ite_false,ite_true] at z l
  omega
theorem strong_connected (t h : E → V) (xs : List E)
    (b : balanced t h xs) (j : joined t h xs) : pathsExist t h := by
  intro x y
  let P := fun v => ∃ w, traceWalk t h x w v
  have p : P x := ⟨[],rfl⟩
  refine j P (flux_closed t h xs P ?_ b) x y p
  rintro e _ ⟨w,hw⟩
  exact ⟨w++[e],(trace_join t h _ _ _ _).mpr ⟨t e,hw,by simp [traceWalk]⟩⟩
theorem take_trail (t h : E → V) (k : Nat) (xs : List E) (l : xs.length ≤ k)
    (a b : V) (p : ∀ f, flux t h xs f = f a - f b) :
    ∃ w ys, xs.Perm (w++ys) ∧ traceWalk t h a w b := by
  classical
  induction k generalizing a xs with
  | _ =>
    by_cases eq : a=b
    · exact ⟨[],xs,List.Perm.refl _,eq⟩
    have some : ∃ e ∈ xs, t e = a := by
      let f : V → Int := fun v => if v=a then 1 else 0
      have aux (zs : List E) (z : 0 < flux t h zs f) : ∃ e ∈ zs, t e=a := by
        induction zs with
        | nil => simp [flux] at z
        | cons e es ih =>
          by_cases r : t e = a
          · exact ⟨e,by simp,r⟩
          change 0 < f (t e)-f (h e)+flux t h es f at z
          have le : 0 ≤ f (h e) := by simp [f]; split <;> omega
          have o : f (t e)=0 := by simp [f,r]
          obtain ⟨i,hi,he⟩ := ih (by omega)
          exact ⟨i,by simp [hi],he⟩
      apply aux
      rw [p]
      simp [f,Ne.symm eq]
    obtain ⟨e,he,r⟩ := some
    obtain ⟨zs,g⟩ : ∃ zs, xs.Perm (e::zs) := ⟨_,List.perm_cons_erase he⟩
    have len := g.length_eq
    rw [List.length_cons] at len
    first
    | omega
    | rename_i k ih
      have d (f) : flux t h zs f = f (h e)-f b := by
        have y := p f
        rw [flux_perm t h _ _ g] at y
        change f (t e)-f (h e)+flux t h zs f = f a - f b at y
        rw [r] at y
        omega
      obtain ⟨w,ys,q,s⟩ := ih zs (by omega) (h e) d
      exact ⟨e::w,ys,g.trans (q.cons e),by rw [traceWalk]; exact ⟨r.symm,s⟩⟩
def seenVertex (t : E → V) (x : V) (w : List E) (z : V) :=
  z=x ∨ ∃ e ∈ w, t e=z
theorem split_seen (t h : E → V) (x z : V) (w : List E)
    (hw : traceWalk t h x w x) (hz : seenVertex t x w z) :
    ∃ u v, w=u++v ∧ traceWalk t h x u z ∧ traceWalk t h z v x := by
  rcases hz with rfl | ⟨e,he,rfl⟩
  · exact ⟨[],w,rfl,rfl,hw⟩
  obtain ⟨u,v,eq⟩ := List.append_of_mem he
  subst w
  obtain ⟨y,a,b⟩ := (trace_join _ _ _ _ _ _).mp hw
  rw [traceWalk] at b
  exact ⟨u,e::v,rfl,b.1 ▸ a,by rw [traceWalk]; exact ⟨rfl,b.2⟩⟩
theorem head_seen (t h : E → V) (x : V) (w : List E) (hw : traceWalk t h x w x)
    (e : E) (he : e ∈ w) : seenVertex t x w (h e) := by
  obtain ⟨u,v,eq⟩ := List.append_of_mem he
  subst w
  obtain ⟨y,_,q⟩ := (trace_join _ _ _ _ _ _).mp hw
  rw [traceWalk] at q
  cases v with
  | nil => exact Or.inl q.2
  | cons i v =>
    have z := q.2
    rw [traceWalk] at z
    exact Or.inr ⟨i,by simp,z.1.symm⟩
theorem euler_tour (t h : E → V) (xs : List E)
    (bal : balanced t h xs) (conn : joined t h xs) (x : V) :
    ∃ w, xs.Perm w ∧ traceWalk t h x w x := by
  classical
  suffices ∀ (k : Nat) (w ys : List E), ys.length ≤ k → xs.Perm (w++ys) →
        traceWalk t h x w x → ∃ z, xs.Perm z ∧ traceWalk t h x z x from
    this xs.length [] xs (by omega) (.refl _) rfl
  intro k
  induction k with
  | zero =>
    intro w ys l a b
    have : ys=[] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨w,by simpa [this] using a,b⟩
  | succ k ih =>
    intro w ys l a b
    have bb : balanced t h ys := by
      intro f
      have e := bal f
      rw [flux_perm t h _ _ a,flux_append,flux_trace t h w f x x b] at e
      omega
    by_cases some : ∃ e ∈ ys, seenVertex t x w (t e)
    · obtain ⟨e,he,p⟩ := some
      obtain ⟨u,v,hu,pu,pv⟩ := split_seen t h x _ w b p
      subst w
      obtain ⟨zs,g⟩ : ∃ zs, ys.Perm (e::zs) := ⟨_,List.perm_cons_erase he⟩
      have d (f) : flux t h zs f = f (h e)-f (t e) := by
        have q := bb f
        rw [flux_perm t h _ _ g] at q
        change f (t e)-f (h e)+flux t h zs f=0 at q
        omega
      obtain ⟨z,rs,q,pz⟩ := take_trail t h zs.length zs (by omega) (h e) (t e) d
      have gp : ys.Perm ((e::z)++rs) := g.trans (q.cons e)
      refine ih (u++((e::z)++v)) rs ?_ ?_ ?_
      · have r := gp.length_eq
        simp only [List.length_append,List.length_cons] at r
        omega
      · have m := a.trans (gp.append_left (u++v))
        have r := (List.perm_append_comm_assoc v (e::z) rs).append_left u
        simp only [List.append_assoc] at m ⊢
        exact m.trans r
      · apply (trace_join _ _ _ _ _ _).mpr
        refine ⟨t e,pu,(trace_join _ _ _ _ _ _).mpr ⟨t e,?_,pv⟩⟩
        rw [traceWalk]
        exact ⟨rfl,pz⟩
    · have cl : ∀ e ∈ ys, seenVertex t x w (t e) → seenVertex t x w (h e) :=
        fun e he p => False.elim (some ⟨e,he,p⟩)
      have every (v : V) : seenVertex t x w v := by
        apply conn (seenVertex t x w) _ x v (Or.inl rfl)
        intro e he
        rcases List.mem_append.mp (a.mem_iff.mp he) with hw|hy
        · exact ⟨fun _ => head_seen _ _ x w b e hw,fun _ => Or.inr ⟨e,hw,rfl⟩⟩
        · exact flux_closed t h ys _ cl bb e hy
      cases ys with
      | nil => exact ⟨w,by simpa using a,b⟩
      | cons y ys => exact False.elim (some ⟨y,by simp,every _⟩)
def diagramVisits (t : E → V) (b : E → Nat) (f : V → Fin n)
    (xs : List E) (p : Fin n) := tot xs (fun e => arc (f (t e)) (b e) p)
theorem diagram_mass (t : E → V) (b : E → Nat) (f : V → Fin n) (xs : List E) :
    S (diagramVisits t b f xs) = tot xs (fun e => (b e : Int)) := by
  induction xs with
  | nil => change S (n:=n) (fun _ => 0) = 0; simp [scon]
  | cons e es ih =>
    unfold diagramVisits at *
    simp only [tc,sadd,mass,ih]
theorem diagram_flux (t h : E → V) (b : E → Nat) (f : V → Fin n)
    (xs : List E) (q : respects t h (fun e => Fin.ofNat n (b e)) f) (p : Fin n) :
    D (diagramVisits t b f xs) p = flux t h xs (fun v => hit (f v) p) := by
  induction xs with
  | nil => simp [diagramVisits,D,flux]
  | cons e es ih =>
    have he := darc (f (t e)) (b e) p
    rw [← q e] at he
    simp only [diagramVisits,D,flux,tc] at *
    omega
theorem visits_at_least (s v : Fin n) (k : Nat) (hk : 0<k) :
    hit s v ≤ arc s k v := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [arc]
    | succ k =>
      have a := ih (by omega)
      have h : 0 ≤ hit (s+Fin.ofNat n (k+1)) v := by unfold hit; split <;> omega
      change _ ≤ arc s (k+1) v + hit (s+Fin.ofNat n (k+1)) v
      omega
def outCount [DecidableEq V] (t : E → V) (xs : List E) (x : V) :=
  tot xs (fun e => if t e=x then 1 else 0)
theorem diagram_degree [DecidableEq V] (t h : E → V) (b : E → Nat)
    (xs : List E) (a : balanced t h xs) (pos : ∀ e, 0<b e)
    (f : V → Fin n) (q : respects t h (fun e => Fin.ofNat n (b e)) f) (v : V) :
    n * outCount t xs v ≤ tot xs (fun e => (b e : Int)) := by
  have d (p : Fin n) : D (diagramVisits t b f xs) p = 0 := by
    rw [diagram_flux t h b f xs q,a]
  have const : diagramVisits t b f xs =
      fun _ => diagramVisits t b f xs (f v) := by
    funext p
    simpa [← assoc] using flat _ d (f v) (inv (f v)+p)
  have cap (ys : List E) : outCount t ys v ≤ diagramVisits t b f ys (f v) := by
    induction ys with
    | nil => simp [outCount,diagramVisits]
    | cons e es ih =>
      have u := visits_at_least (f (t e)) (f v) (b e) (pos e)
      simp only [outCount,diagramVisits,tc] at *
      by_cases he : t e=v
      · simp only [he,hit,ite_true] at u ⊢
        omega
      · have l : 0 ≤ hit (f (t e)) (f v) := by unfold hit; split <;> omega
        simp only [he,ite_false]
        omega
  rw [← diagram_mass t b f xs,const,scon]
  exact Int.mul_le_mul_of_nonneg_left (cap xs) (by omega)
theorem degree_three [DecidableEq V] (t h : E → V) (b : E → Nat)
    (xs : List E) (a : balanced t h xs) (j : joined t h xs)
    (pos : ∀ e, 0<b e) (test : simpleTest t h (fun e => Fin.ofNat n (b e)))
    (bound : tot xs (fun e => (b e : Int)) ≤ 3*(n:Int)) (v : V) :
    outCount t xs v ≤ 3 := by
  obtain ⟨f,⟨q,_⟩,_⟩ :=
    (consistent_cycles _ _ _ (strong_connected t h xs a j) v).mp test 0
  have u := diagram_degree t h b xs a pos f q v
  have hn : 0 < (n:Int) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [Int.mul_comm] at bound
  by_cases e : outCount t xs v ≤ 3
  · exact e
  have := Int.mul_lt_mul_of_pos_left (show 3 < outCount t xs v by omega) hn
  omega
theorem out_count_eq [DecidableEq V] (t : E → V) (xs : List E) (v : V) :
    outCount t xs v = ((xs.map t).count v : Int) := by
  induction xs with
  | nil => simp [outCount]
  | cons e es ih =>
    unfold outCount at *
    simp only [tc,List.map_cons,List.count_cons,beq_iff_eq,ih]
    split <;> omega
theorem balance_counts [DecidableEq V] (t h : E → V) (xs : List E) :
    balanced t h xs ↔ ∀ v, outCount t xs v = outCount h xs v := by
  have e (f : V → Int) : flux t h xs f = tot (xs.map t) f - tot (xs.map h) f := by
    unfold flux
    induction xs <;> simp_all only [tc,tn,List.map_cons,List.map_nil] <;> omega
  have c (z : E → V) (v : V) :
      outCount z xs v = tot (xs.map z) (fun y => if y=v then 1 else 0) := by
    simp [outCount,tot,Function.comp_def]
  constructor
  · intro b v
    have p := b (fun y => if y=v then 1 else 0)
    rw [e,← c,← c] at p
    omega
  · intro b f
    have hp : (xs.map t).Perm (xs.map h) := by
      apply List.perm_iff_count.mpr
      intro a
      have y := b a
      rw [out_count_eq,out_count_eq] at y
      omega
    have u {x y : List V} (p : x.Perm y) : tot x f = tot y f := by
      induction p <;> simp_all only [tc] <;> omega
    rw [e,u hp,Int.sub_self]
theorem cycle_mod (b : E → Nat) (w : List E) :
    gainSum (fun i => Fin.ofNat n (b i)) w = 0 ↔ n ∣ (w.map b).sum := by
  have e : gainSum (fun i => Fin.ofNat n (b i)) w = Fin.ofNat n (w.map b).sum := by
    induction w with
    | nil => simp [gainSum]
    | cons i w ih =>
      simp only [gainSum,ih,List.map_cons,List.sum_cons]
      apply Fin.ext
      exact (Nat.add_mod _ _ _).symm
  rw [e,Nat.dvd_iff_mod_eq_zero]
  exact ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
theorem cycle_lower (b : E → Nat) (w : List E) (pos : ∀ e, 0 < b e)
    (ne : w ≠ []) (zero : gainSum (fun i => Fin.ofNat n (b i)) w = 0) :
    n ≤ (w.map b).sum := by
  apply Nat.le_of_dvd _ ((cycle_mod b w).mp zero)
  cases w with
  | nil => contradiction
  | cons a w => simp only [List.map_cons,List.sum_cons]; have := pos a; omega
def cycleList (t h : E → V) (ws : List (List E)) :=
  ∀ w ∈ ws, w ≠ [] ∧ (w.map t).Nodup ∧ ∃ z, traceWalk t h z w z
theorem cycle_decomposition (t h : E → V) (w : List E) (x : V)
    (q : traceWalk t h x w x) :
    ∃ ws : List (List E), w.Perm ws.flatten ∧ cycleList t h ws := by
  classical
  suffices ∀ k (v : List E) (z : V), v.length ≤ k → traceWalk t h z v z →
      ∃ ws : List (List E), v.Perm ws.flatten ∧ cycleList t h ws from
    this w.length w x (by omega) q
  intro k
  induction k with
  | zero =>
    intro v z l _
    have : v=[] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨[],by simp [this],by simp [cycleList]⟩
  | succ k ih =>
    intro v z l p
    by_cases en : v=[]
    · exact ⟨[],by simp [en],by simp [cycleList]⟩
    by_cases e : (v.map t).Nodup
    · exact ⟨[v],by simp,by simpa [cycleList] using And.intro en (And.intro e
        (show ∃ y, traceWalk t h y v y from ⟨z,p⟩))⟩
    obtain ⟨a,b,c,u,o,hv,ho⟩ := split_repeat t v e
    subst v
    obtain ⟨r,ha,hb⟩ := (trace_join t h _ _ a _).mp p
    obtain ⟨s,hc,hd⟩ := (trace_join t h _ _ (u::b) (o::c)).mp hb
    have he : r = s := by
      rw [traceWalk] at hc hd
      exact hc.1.trans (ho.trans hd.1.symm)
    subst s
    simp only [List.length_append,List.length_cons] at l
    obtain ⟨as,pa,ca⟩ := ih (u::b) r (by simp; omega) hc
    obtain ⟨bs,pb,cb⟩ := ih (a++o::c) z (by simp; omega)
      ((trace_join t h _ _ _ _).mpr ⟨r,ha,hd⟩)
    refine ⟨as++bs,?_,?_⟩
    · rw [List.flatten_append]
      apply List.Perm.trans _ (pa.append pb)
      simpa only [List.append_assoc,List.cons_append] using
        (List.perm_append_comm (l₁:=a) (l₂:=u::b)).append_right (o::c)
    · intro d hd
      exact (List.mem_append.mp hd).elim (ca d) (cb d)
theorem cycle_occurrences [DecidableEq V] (t h : E → V) (w : List E) (ws : List (List E))
    (p : w.Perm ws.flatten) (c : cycleList t h ws) (v : V) :
    outCount t w v = tot ws (fun u => if v ∈ u.map t then 1 else 0) := by
  rw [out_count_eq,(p.map t).count_eq]
  clear p
  induction ws with
  | nil => simp
  | cons x xs ih =>
    have nd := (c x (by simp)).2.1
    have e := ih (fun z hz => c z (by simp [hz]))
    rw [List.flatten_cons,List.map_append,List.count_append,Int.natCast_add,e,tc]
    rw [nd.count]
    split <;> simp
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
theorem ready_iff (a : Times) (xs : List Nat) (t x : Nat) :
    x ∈ readyD a xs t ↔ x ∈ xs ∧ a x ≤ t := by simp [readyD]
theorem schedule_iff (a : Times) (xs ts ys : List Nat) (sz : xs.length=ts.length) :
    ys ∈ schedules a xs ts ↔ ys.Perm xs ∧ allowedD a ys ts := by
  induction ts generalizing xs ys with
  | nil =>
    simp only [List.length_nil] at sz
    have h := List.length_eq_zero_iff.mp sz
    subst xs
    cases ys <;> simp [schedules,allowedD]
  | cons t ts ih =>
    rw [schedules,List.mem_flatMap]
    constructor
    · rintro ⟨x,h,g⟩
      obtain ⟨r,p⟩ := (ready_iff _ _ _ _).mp h
      obtain ⟨l,u,rfl⟩ := List.mem_map.mp g
      have e : (xs.erase x).length=ts.length := by rw [List.length_erase_of_mem r,sz]; simp
      obtain ⟨q,z⟩ := (ih _ _ e).mp u
      exact ⟨(q.cons x).trans (List.perm_cons_erase r).symm,p,z⟩
    · rintro ⟨q,z⟩
      cases ys with
      | nil => contradiction
      | cons x l =>
        have r := q.mem_iff.mp (show x ∈ x::l by simp)
        have e : (xs.erase x).length=ts.length := by rw [List.length_erase_of_mem r,sz]; simp
        rw [allowedD] at z
        refine ⟨x,(ready_iff _ _ _ _).mpr ⟨r,z.1⟩,List.mem_map.mpr ⟨l,?_,rfl⟩⟩
        exact (ih _ _ e).mpr ⟨(q.trans (List.perm_cons_erase r)).cons_inv,z.2⟩
theorem ready_delete (a : Times) (xs : List Nat) (x t : Nat) (hx : x∈xs) (h : a x≤t) :
    (readyD a xs t).length=(readyD a (xs.erase x) t).length+1 := by
  have p := (List.perm_cons_erase hx).filter (fun y => decide (a y ≤ t))
  simpa only [readyD,List.filter_cons,decide_eq_true h,ite_true,List.length_cons] using p.length_eq
theorem rooms_delete (a : Times) (xs : List Nat) (ts : List Nat) (x i : Nat)
    (hx : x ∈ xs) (h : ∀ t ∈ ts, a x ≤ t) :
    rooms a (xs.erase x) i ts = rooms a xs (i+1) ts := by
  induction ts generalizing i with
  | nil => rfl
  | cons t ts ih =>
    rw [rooms,rooms,ih _ (fun u g => h u (by simp [g])),ready_delete a xs x t hx (h _ (by simp))]
    simp
def prefixOK (a : Times) (xs : List Nat) (i : Nat) : List Nat → Prop
  | [] => True
  | t::ts => i < (readyD a xs t).length ∧ prefixOK a xs (i+1) ts
theorem prefix_delete (a : Times) (xs ts : List Nat) (x i : Nat)
    (hx : x ∈ xs) (h : ∀ t ∈ ts, a x ≤ t) :
    prefixOK a (xs.erase x) i ts ↔ prefixOK a xs (i+1) ts := by
  induction ts generalizing i with
  | nil => exact Iff.rfl
  | cons t ts ih =>
    rw [prefixOK,prefixOK,ih _ (fun u g => h u (by simp [g])),ready_delete a xs x t hx (h _ (by simp))]
    simp
theorem schedule_prefix (a : Times) (xs ts ys : List Nat) (o : orderedD ts)
    (m : ys ∈ schedules a xs ts) : prefixOK a xs 0 ts := by
  induction ts generalizing xs ys with
  | nil => trivial
  | cons t ts ih =>
    obtain ⟨p,q⟩ := List.pairwise_cons.mp o
    rw [schedules,List.mem_flatMap] at m
    obtain ⟨x,hx,h⟩ := m
    obtain ⟨u,v,_⟩ := List.mem_map.mp h
    obtain ⟨g,e⟩ := (ready_iff _ _ _ _).mp hx
    rw [prefixOK,← prefix_delete a xs ts x 0 g (fun r hr => Nat.le_trans e (p r hr))]
    exact ⟨List.length_pos_of_mem hx, ih _ _ q v⟩
theorem schedule_size (a : Times) (xs ts : List Nat) (o : orderedD ts)
    (p : prefixOK a xs 0 ts) :
    (schedules a xs ts).length = multiplicity (rooms a xs 0 ts) := by
  induction ts generalizing xs with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨r,v⟩ := List.pairwise_cons.mp o
    rw [prefixOK] at p
    let F (x : Nat) := (schedules a (xs.erase x) ts).map (fun l => x::l)
    have k (x) (h : x∈readyD a xs t) :
        (F x).length=multiplicity (rooms a xs 1 ts) := by
      obtain ⟨g,e⟩ := (ready_iff _ _ _ _).mp h
      have z (u) (hu : u ∈ ts) : a x ≤ u := Nat.le_trans e (r u hu)
      unfold F
      rw [List.length_map,ih _ v ((prefix_delete _ _ _ _ 0 g z).mpr p.2),
        rooms_delete _ _ _ _ _ g z]
    have aux (ys : List Nat) (mem : ∀ x ∈ ys, x ∈ readyD a xs t) :
        (ys.flatMap F).length=ys.length*multiplicity (rooms a xs 1 ts) := by
      induction ys with
      | nil => simp
      | cons x ys hy =>
        rw [List.flatMap_cons,List.length_append,k x (mem _ (by simp)),
          hy (fun y h => mem y (by simp [h])),List.length_cons,Nat.succ_mul,Nat.add_comm]
    have pos := p.1
    rw [schedules,aux _ (fun _ h => h),rooms]
    simp only [multiplicity,List.map_cons,List.prod_cons]
    rw [show ((readyD a xs t).length-(0+1)).succ=(readyD a xs t).length by omega]
theorem schedule_nodup (a : Times) (xs ts : List Nat) (q : xs.Nodup) :
    (schedules a xs ts).Nodup := by
  induction ts generalizing xs with
  | nil => simp [schedules]
  | cons t ts ih =>
    let f (x : Nat) := (schedules a (xs.erase x) ts).map (fun l => x::l)
    have u (x : Nat) : (f x).Nodup := by
      letI : LawfulBEq Nat := {
        rfl := by intro a; exact decide_eq_true (Eq.refl a)
        eq_of_beq := by intro a b h; exact of_decide_eq_true h }
      suffices ∀ z : List (List Nat), z.Nodup → (z.map (fun l => x::l)).Nodup from
        this _ (ih _ (q.erase x))
      intro z nd
      induction z with
      | nil => exact List.nodup_nil
      | cons y ys hy =>
        obtain ⟨h,r⟩ := List.nodup_cons.mp nd
        rw [List.map_cons]
        refine List.nodup_cons.mpr ⟨?_,hy r⟩
        intro g
        obtain ⟨l,hl,e⟩ := List.mem_map.mp g
        cases e
        exact h hl
    have go (l : List Nat) (p : l.Nodup) : (l.flatMap f).Nodup := by
      induction l with
      | nil => simp
      | cons x l hl =>
        obtain ⟨g,r⟩ := List.nodup_cons.mp p
        have b := hl r
        have d (y) (hy : y ∈ f x) : y ∉ l.flatMap f := by
          intro h
          obtain ⟨s,_,rfl⟩ := List.mem_map.mp hy
          obtain ⟨v,m,iv⟩ := List.mem_flatMap.mp h
          obtain ⟨s',_,e⟩ := List.mem_map.mp iv
          cases e
          exact g m
        rw [List.flatMap_cons]
        suffices ∀ w : List (List Nat), w.Nodup → (∀ y ∈ w, y ∉ l.flatMap f) →
            (w++l.flatMap f).Nodup from this _ (u x) d
        intro w nd dis
        induction w with
        | nil => exact b
        | cons y ys hm =>
          obtain ⟨n,k⟩ := List.nodup_cons.mp nd
          rw [List.cons_append]
          refine List.nodup_cons.mpr ⟨?_,hm k (fun z hz => dis z (List.mem_cons_of_mem _ hz))⟩
          intro h
          exact (List.mem_append.mp h).elim n (dis y List.mem_cons_self)
    exact go _ (q.filter _)
def contactsD (a : Times) : List Nat → List Nat → Nat
  | _::ys, t::ts => (readyD a ys t).length + contactsD a ys ts
  | _, _ => 0
theorem schedule_contacts (a : Times) (xs ts ys : List Nat) (o : orderedD ts)
    (sz : xs.length=ts.length) (m : ys ∈ schedules a xs ts) :
    contactsD a ys ts = (rooms a xs 0 ts).sum := by
  induction ts generalizing xs ys with
  | nil => cases ys <;> rfl
  | cons t ts ih =>
    obtain ⟨p,q⟩ := List.pairwise_cons.mp o
    rw [schedules,List.mem_flatMap] at m
    obtain ⟨x,hx,h⟩ := m
    obtain ⟨u,v,rfl⟩ := List.mem_map.mp h
    obtain ⟨g,e⟩ := (ready_iff _ _ _ _).mp hx
    have l : (xs.erase x).length=ts.length := by rw [List.length_erase_of_mem g,sz]; simp
    have z : (readyD a u t).length = (readyD a (xs.erase x) t).length :=
      (((schedule_iff _ _ _ _ l).mp v).1.filter _).length_eq
    rw [contactsD,ih _ _ q l v,rooms,rooms_delete _ _ _ _ _ g (fun r hr => Nat.le_trans e (p r hr)),
      List.sum_cons,z,ready_delete _ _ _ _ g e]
    simp
variable {n : Nat} [NeZero n]
def clk (r x : Fin n) := (x+inv r).val
theorem clk_inv (r x : Fin n) : r+Fin.ofNat n (clk r x) = x := by
  have e : Fin.ofNat n (clk r x) = x+inv r := Fin.ext (Nat.mod_eq_of_lt (x+inv r).isLt)
  rw [e,comm,cancel']
theorem clk_step (r x : Fin n) (j : Nat) :
    clk r (x+Fin.ofNat n j)=(clk r x+j)%n := by
  unfold clk
  rw [assoc,comm (Fin.ofNat n j),← assoc]
  change ((x+inv r).val+j%n)%n=_
  rw [Nat.add_mod_mod]
theorem clk_last (r : Fin n) : clk r (r+inv 1)=n-1 := by
  have e : Fin.ofNat n (n-1) = inv (1:Fin n) := by
    unfold inv
    by_cases h : n=1
    · have z : (1:Fin n).val=0 := by omega
      rw [z,Nat.sub_zero]
      apply Fin.ext
      change (n-1)%n=n%n
      rw [h]
    · have e : (1:Fin n).val=1 := Nat.mod_eq_of_lt (show 1<n by have := Nat.pos_of_ne_zero (NeZero.ne n); omega)
      rw [e]
  rw [← e,clk_step]
  simp [clk,Nat.mod_eq_of_lt (show n-1<n by omega)]
theorem clk_unwrap (r x : Fin n) (k : Nat) (a : arc x k (r+inv 1) = 0) :
    clk r x + k < n := by
  induction k with
  | zero => exact (x+inv r).isLt
  | succ k ih =>
    have p := visits_nonneg [(x,k)] (r+inv 1)
    simp only [visits,Int.add_zero] at p
    simp only [arc,hit] at a
    split at a
    · omega
    · rename_i h
      have q := ih (by omega)
      by_cases e : clk r x+k=n-1
      · have b := clk_step r x k
        rw [Nat.mod_eq_of_lt q,e,← clk_last r] at b
        apply False.elim
        apply h
        exact (clk_inv r _).symm.trans ((congrArg (fun j => r+Fin.ofNat n j) b).trans (clk_inv _ _))
      omega
theorem vacantD (w : Walks n) (h : span w<n) : ∃ r, visits w (r+inv 1) = 0 := by
  by_cases e : ∃ x, visits w x=0
  · obtain ⟨x,p⟩ := e
    exact ⟨x+1,by rwa [cancel]⟩
  have q (v) : 1≤visits w v := by
    have b := visits_nonneg w v
    have c : visits w v ≠ 0 := fun p => e ⟨v,p⟩
    omega
  have a (l : List (Fin n)) : (l.length:Int) ≤ tot l (visits w) := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.length_cons,tc]
      have := q x
      omega
  have b : ((List.finRange n).length:Int) ≤ S (visits w) := a _
  rw [visits_mass,List.length_finRange] at b
  omega
theorem unwrap_list (r : Fin n) (w : Walks n) (a : visits w (r+inv 1)=0) :
    ∀ p ∈ w, clk r p.1 + p.2 < n := by
  induction w with
  | nil => simp
  | cons p w ih =>
    obtain ⟨x,k⟩ := p
    simp only [visits] at a
    have h := visits_nonneg w (r+inv 1)
    have q := visits_nonneg [(x,k)] (r+inv 1)
    simp only [visits,Int.add_zero] at q
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact clk_unwrap r x k (by omega)
    · exact ih (by omega) p hp
def orderedWalk (a : Times) : List Nat → List Nat → List Nat → Prop
  | [], [], [] => True
  | y::ys, t::ts, g::gs => a y+g=t ∧ orderedWalk a ys ts gs
  | _, _, _ => False
def recordD (xs : List Nat) (A : Nat → Fin n) (B : List (Fin n)) (s : Nat) (ys : List Nat)
    (w : Walks n) := ys.Perm xs ∧ w.map Prod.fst=ys.map A ∧ ends w=B ∧ span w=s
theorem common_cut (xs : List Nat) (A : Nat → Fin n) (B : List (Fin n)) (s : Nat) (hs : s<n)
    (ok : ∃ ys w, recordD xs A B s ys w) :
    ∃ r, ∀ ys w, recordD xs A B s ys w → ∀ p ∈ w, clk r p.1+p.2<n := by
  obtain ⟨ys,w,p,q,h,m⟩ := ok
  obtain ⟨r,z⟩ := vacantD w (by omega)
  refine ⟨r,?_⟩
  rintro us v ⟨p',q',h',m'⟩
  have eq : visits v = visits w := by
    apply same_flow _ _ (by rw [visits_mass,visits_mass,m,m'])
    intro i
    rw [visits_flow,visits_flow,q,q',h,h',ticks_perm ((p'.trans p.symm).map A)]
  exact unwrap_list _ _ (by rwa [eq])
theorem unwrap_record (A : Nat → Fin n) (r : Fin n) (ys : List Nat) (w : Walks n)
    (e : w.map Prod.fst=ys.map A) (h : ∀ p ∈ w, clk r p.1+p.2<n) :
    orderedWalk (clk r ∘ A) ys ((ends w).map (clk r)) (w.map Prod.snd) := by
  induction ys generalizing w with
  | nil =>
    cases w with
    | nil => trivial
    | cons => contradiction
  | cons x ys ih =>
    cases w with
    | nil => contradiction
    | cons p w =>
      obtain ⟨z,l⟩ := p
      simp only [List.map_cons,List.cons.injEq] at e
      obtain ⟨rfl,hx⟩ := e
      have a : clk r (A x)+l<n := h (A x,l) (by simp)
      refine ⟨?_,ih _ hx (fun p g => h p (by simp [g]))⟩
      simp only [Function.comp_apply,clk_step,Nat.mod_eq_of_lt a]
theorem walk_totalD (a : Times) (ys ts gs : List Nat) (q : orderedWalk a ys ts gs) :
    (ys.map a).sum+gs.sum=ts.sum ∧ allowedD a ys ts ∧ ys.length=ts.length := by
  induction ys generalizing ts gs with
  | nil =>
    cases ts <;> cases gs <;> simp_all [orderedWalk,allowedD]
  | cons y ys ih =>
    cases ts with
    | nil => cases gs <;> contradiction
    | cons t ts =>
      cases gs with
      | nil => contradiction
      | cons g gs =>
        rw [orderedWalk] at q
        obtain ⟨e,h,k⟩ := ih _ _ q.2
        simp only [List.map_cons,List.sum_cons,allowedD,List.length_cons,k,h]
        simp only [and_true]
        have b := q.1
        grind
theorem timeline (A : Nat → Fin n) (r : Fin n) (ys : List Nat) (B : List (Fin n))
    (p : allowedD (clk r ∘ A) ys (B.map (clk r))) :
    ∃ w : Walks n, w.map Prod.fst=ys.map A ∧ ends w=B ∧
      (ys.map (clk r ∘ A)).sum + span w = (B.map (clk r)).sum := by
  induction ys generalizing B with
  | nil =>
    cases B with
    | nil => exact ⟨[],rfl,rfl,rfl⟩
    | cons => contradiction
  | cons y ys ih =>
    cases B with
    | nil => contradiction
    | cons x B =>
      rw [List.map_cons,allowedD] at p
      obtain ⟨w,e,q,s⟩ := ih _ p.2
      let g := clk r x-clk r (A y)
      have eq : clk r (A y)+g=clk r x := Nat.add_sub_of_le p.1
      have h : A y+Fin.ofNat n g = x := by
        have l := clk_step r (A y) g
        rw [eq,Nat.mod_eq_of_lt (show clk r x<n from (x+inv r).isLt)] at l
        exact (clk_inv r _).symm.trans ((congrArg (fun j => r+Fin.ofNat n j) l).trans (clk_inv _ _))
      refine ⟨(A y,g)::w,by simp [e],?_,?_⟩
      · unfold ends at *
        simp only [List.map_cons,h,q]
      · simp only [span,List.map_cons,List.sum_cons,Function.comp_apply] at *
        omega
theorem walk_unique (r : Fin n) (w v : Walks n)
    (a : ∀ p ∈ w, clk r p.1+p.2<n) (b : ∀ p ∈ v, clk r p.1+p.2<n)
    (same : w.map Prod.fst=v.map Prod.fst) (e : ends w=ends v) : w=v := by
  induction w generalizing v with
  | nil => cases v <;> first | rfl | contradiction
  | cons p w ih =>
    obtain ⟨x,i⟩ := p
    cases v with
    | nil => contradiction
    | cons q v =>
      obtain ⟨y,j⟩ := q
      simp only [List.map_cons,List.cons.injEq] at same
      obtain ⟨rfl,t⟩ := same
      unfold ends at e
      simp only [List.map_cons,List.cons.injEq] at e
      have g := congrArg (clk r) e.1
      have h : clk r x+i<n := a (x,i) (by simp)
      have u : clk r x+j<n := b (x,j) (by simp)
      rw [clk_step,clk_step,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt u] at g
      have ij : i=j := by omega
      rw [ij,ih _ (fun p hp => a p (by simp [hp])) (fun p hp => b p (by simp [hp])) t e.2]
theorem time_weight (a : Times) (u v : List Nat) (p : u.Perm v) : (u.map a).sum=(v.map a).sum := by
  induction p <;> simp_all only [List.map_cons,List.sum_cons] <;> omega
theorem pool_exact (xs : List Nat) (A : Nat → Fin n) (B : List (Fin n)) (s : Nat)
    (hs : s<n) (ok : ∃ ys w, recordD xs A B s ys w) :
    ∃ r, ∀ ys, (ys ∈ schedules (clk r ∘ A) xs (B.map (clk r)) ↔
      ∃ w, recordD xs A B s ys w ∧ ∀ v, recordD xs A B s ys v → v=w) := by
  obtain ⟨r,z⟩ := common_cut _ _ _ _ hs ok
  obtain ⟨us,u,h⟩ := ok
  have p := unwrap_record A r us u h.2.1 (z us u h)
  rw [h.2.2.1] at p
  obtain ⟨m,_,e⟩ := walk_totalD _ _ _ _ p
  have sz := h.1.length_eq.symm.trans e
  refine ⟨r,?_⟩
  intro ys
  rw [schedule_iff _ _ _ _ sz]
  constructor
  · rintro ⟨q,g⟩
    obtain ⟨w,a,b,c⟩ := timeline A r ys B g
    rw [time_weight _ _ _ (q.trans h.1.symm)] at c
    have d : span w=s := by
      change (us.map _).sum + span u=_ at m
      rw [h.2.2.2] at m
      omega
    have l : recordD xs A B s ys w := ⟨q,a,b,d⟩
    exact ⟨w,l,fun v f => walk_unique r v w (z _ _ f) (z _ _ l) (f.2.1.trans a.symm)
      (f.2.2.1.trans b.symm)⟩
  · rintro ⟨w,l,_⟩
    have q := unwrap_record _ r _ _ l.2.1 (z _ _ l)
    rw [l.2.2.1] at q
    exact ⟨l.1,(walk_totalD _ _ _ _ q).2.1⟩
def meetsPool (p q : Fin n × Nat) :=
  ∃ i j : Nat, i≤p.2 ∧ j≤q.2 ∧ p.1+Fin.ofNat n i=q.1+Fin.ofNat n j
theorem closed_clock (r : Fin n) (p : Fin n × Nat) (e : clk r p.1+p.2<n) (z : Fin n) :
    (∃ i : Nat, i≤p.2 ∧ p.1+Fin.ofNat n i=z) ↔
    clk r p.1≤clk r z ∧ clk r z≤clk r p.1+p.2 := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    rw [clk_step,Nat.mod_eq_of_lt (by omega)]
    omega
  · rintro ⟨a,b⟩
    let i := clk r z-clk r p.1
    have u : clk r p.1+i=clk r z := Nat.add_sub_of_le a
    have h := clk_step r p.1 i
    rw [Nat.mod_eq_of_lt (by omega),u] at h
    exact ⟨i,by omega,(clk_inv r _).symm.trans ((congrArg (fun j => r+Fin.ofNat n j) h).trans
      (clk_inv _ _))⟩
theorem contact_clock (r : Fin n) (p q : Fin n × Nat)
    (e : clk r p.1+p.2<n) (f : clk r q.1+q.2<n)
    (h : clk r p.1+p.2≤clk r q.1+q.2) :
    meetsPool p q ↔ clk r q.1 ≤ clk r p.1+p.2 := by
  constructor
  · rintro ⟨i,j,u,v,g⟩
    have m := congrArg (clk r) g
    rw [clk_step,clk_step,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at m
    omega
  · intro u
    obtain ⟨j,v,b⟩ := (closed_clock r q f (p.1+Fin.ofNat n p.2)).mpr
      (by rw [clk_step,Nat.mod_eq_of_lt e]; exact ⟨u,h⟩)
    exact ⟨p.2,j,Nat.le_refl _,v,b.symm⟩
theorem cut_cost (r : Fin n) (w : Walks n) (e : ∀ p ∈ w, clk r p.1+p.2<n) :
    ((w.map Prod.fst).map (clk r)).sum + span w = ((ends w).map (clk r)).sum := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    have z := ih (fun x h => e x (by simp [h]))
    simp only [ends,span,List.map_cons,List.sum_cons] at *
    rw [clk_step,Nat.mod_eq_of_lt (e p (by simp))]
    omega
theorem perm_liftD {α β : Type} (f : α → β) (xs : List α) (ys : List β)
    (p : (xs.map f).Perm ys) : ∃ us : List α, us.Perm xs ∧ us.map f=ys := by
  classical
  induction ys generalizing xs with
  | nil =>
    have e := p.length_eq
    simp at e
    exact ⟨[],by rw [e],rfl⟩
  | cons y ys ih =>
    have h := p.mem_iff.mpr (show y∈y::ys by simp)
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    have r := List.perm_cons_erase hx
    obtain ⟨u,q,e⟩ := ih _ (((r.symm.map f).trans p).cons_inv)
    exact ⟨x::u,(q.cons _).trans r.symm,by simp [e]⟩
omit [NeZero n] in
theorem span_permD (w v : Walks n) (p : w.Perm v) : span w=span v := by
  unfold span
  induction p <;> simp_all only [List.map_cons,List.sum_cons] <;> omega
theorem sorted_pool (xs : List Nat) (A : Nat → Fin n) (B : List (Fin n)) (s : Nat)
    (hs : s<n) (nd : xs.Nodup) (w : Walks n) (m : span w=s)
    (st : (w.map Prod.fst).Perm (xs.map A)) (en : (ends w).Perm B) :
    ∃ r, ∀ C : List (Fin n), C.Perm B → orderedD (C.map (clk r)) →
    let a := clk r ∘ A
    let ts := C.map (clk r)
    let ys := schedules a xs ts
    (∀ l, l∈ys ↔ ∃ v, recordD xs A C s l v ∧ ∀ u, recordD xs A C s l u → u=v) ∧
    ys.Nodup ∧ ys.length=multiplicity (rooms a xs 0 ts) ∧
    ∀ l ∈ ys, contactsD a l ts=(rooms a xs 0 ts).sum := by
  obtain ⟨r,q⟩ := vacantD w (by omega)
  have orig := cut_cost r w (unwrap_list _ _ q)
  have perm (u v : List (Fin n)) (p : u.Perm v) : (u.map (clk r)).sum=(v.map (clk r)).sum := by
    induction p <;> simp_all only [List.map_cons,List.sum_cons] <;> omega
  refine ⟨r,?_⟩
  intro C h o a ts ys
  have sz : xs.length=ts.length := by
    have x := st.length_eq
    have y := (en.trans h.symm).length_eq
    simp only [ends,List.length_map] at x y
    simp only [ts,List.length_map]
    omega
  have spec (l : List Nat) : l ∈ ys ↔
      ∃ v, recordD xs A C s l v ∧ ∀ u, recordD xs A C s l u → u=v := by
    have z (u) (p : recordD xs A C s l u) : ∀ i ∈ u, clk r i.1+i.2<n := by
      have e : visits u=visits w := by
        apply same_flow _ _ (by rw [visits_mass,visits_mass,m,p.2.2.2])
        intro i
        rw [visits_flow,visits_flow,p.2.1,p.2.2.1,ticks_perm (p.1.map A),ticks_perm st,
          ticks_perm h,ticks_perm en]
      exact unwrap_list _ _ (by rwa [e])
    rw [show ys=schedules a xs ts from rfl,schedule_iff _ _ _ _ sz]
    constructor
    · rintro ⟨g,b⟩
      obtain ⟨v,f,j,k⟩ := timeline A r l C b
      have b' := orig
      rw [perm _ _ (st.trans (g.symm.map A)),perm _ _ (en.trans h.symm),m,List.map_map] at b'
      have p : recordD xs A C s l v := ⟨g,f,j,by omega⟩
      exact ⟨v,p,fun u d => walk_unique _ _ _ (z _ d) (z _ p) (d.2.1.trans f.symm)
        (d.2.2.1.trans j.symm)⟩
    · rintro ⟨v,p,_⟩
      have b := unwrap_record _ _ _ _ p.2.1 (z _ p)
      rw [p.2.2.1] at b
      exact ⟨p.1,(walk_totalD _ _ _ _ b).2.1⟩
  refine ⟨spec,schedule_nodup _ _ _ nd,schedule_size a xs ts o ?_,
    fun l g => schedule_contacts a xs ts l o sz g⟩

  obtain ⟨v,l,e⟩ := perm_liftD (fun p : Fin n × Nat => p.1 + Fin.ofNat n p.2) w C (en.trans h.symm)
  obtain ⟨us,g,b⟩ := perm_liftD A xs (v.map Prod.fst) (st.symm.trans (l.symm.map _))
  have t := unwrap_record _ r _ _ b.symm (unwrap_list r v (by
    have u : visits v=visits w := by
      apply same_flow _ _ (by rw [visits_mass,visits_mass,span_permD _ _ l])
      intro i
      rw [visits_flow,visits_flow,ticks_perm (l.map Prod.fst)]
      unfold ends
      rw [ticks_perm (l.map _)]
    rwa [u]))
  rw [show ends v=C from e] at t
  exact schedule_prefix _ _ _ us o ((schedule_iff _ _ _ _ sz).mpr ⟨g,(walk_totalD _ _ _ _ t).2.1⟩)
def choosesFirst (a : Times) : List Nat → List Nat → Prop
  | [], [] => True
  | x::xs, t::ts => a x ≤ t ∧ (∀ y∈xs, a y≤t → x≤y) ∧ choosesFirst a xs ts
  | _, _ => False
theorem greedy_allowed (a : Times) (xs ts : List Nat) (p : choosesFirst a xs ts) :
    allowedD a xs ts := by
  induction ts generalizing xs with
  | nil => cases xs <;> first | trivial | contradiction
  | cons t ts ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [choosesFirst] at p
      exact ⟨p.1,ih _ p.2.2⟩
theorem greedy_unique (a : Times) (xs ys ts : List Nat) (p : choosesFirst a xs ts)
    (q : choosesFirst a ys ts) (e : xs.Perm ys) : xs=ys := by
  induction ts generalizing xs ys with
  | nil => cases xs <;> cases ys <;> first | rfl | contradiction
  | cons t ts ih =>
    match xs,ys with
    | [],_ => contradiction
    | _,[] => contradiction
    | x::xs,y::ys =>
      rw [choosesFirst] at p q
      have r : x≤y := by
        rcases List.mem_cons.mp (e.mem_iff.mpr (List.mem_cons_self (a:=y) (l:=ys))) with g|g
        · omega
        · exact p.2.1 y g q.1
      have s : y≤x := by
        rcases List.mem_cons.mp (e.mem_iff.mp (List.mem_cons_self (a:=x) (l:=xs))) with g|g
        · omega
        · exact q.2.1 x g p.1
      have h : x=y := by omega
      subst y
      exact congrArg (List.cons x) (ih xs ys p.2.2 q.2.2 e.cons_inv)
theorem first_ready (xs : List Nat) (h : 0<xs.length) : ∃ x ∈ xs, ∀ y ∈ xs, x≤y := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases z : xs=[]
    · exact ⟨x,by simp,by simp [z]⟩
    obtain ⟨m,u,p⟩ := ih (List.length_pos_iff.mpr z)
    by_cases l : x≤m
    · exact ⟨x,by simp,fun y hy => (List.mem_cons.mp hy).elim (by intro; omega)
         (fun v => Nat.le_trans l (p y v))⟩
    · exact ⟨m,by simp [u],fun y hy => (List.mem_cons.mp hy).elim (by intro; omega) (p y)⟩
theorem greedy_exists (a : Times) (xs ts : List Nat) (sz : xs.length=ts.length)
    (o : orderedD ts) (p : prefixOK a xs 0 ts) :
    ∃ ys ∈ schedules a xs ts, choosesFirst a ys ts := by
  induction ts generalizing xs with
  | nil => exact ⟨[],List.mem_cons_self,trivial⟩
  | cons t ts ih =>
    rw [prefixOK] at p
    obtain ⟨x,hx,h⟩ := first_ready _ p.1
    obtain ⟨u,v⟩ := (ready_iff _ _ _ _).mp hx
    have e : (xs.erase x).length=ts.length := by rw [List.length_erase_of_mem u,sz]; simp
    obtain ⟨t0,o'⟩ := List.pairwise_cons.mp o
    have a0 := (prefix_delete _ _ _ _ 0 u (fun z hz => Nat.le_trans v (t0 z hz))).mpr p.2
    obtain ⟨ys,q,c⟩ := ih _ e o' a0
    refine ⟨x::ys,?_,v,?_,c⟩
    · rw [schedules,List.mem_flatMap]
      exact ⟨x,hx,List.mem_map.mpr ⟨ys,q,rfl⟩⟩
    · intro y hy b
      have w := ((schedule_iff _ _ _ _ e).mp q).1.mem_iff.mp hy
      exact h _ ((ready_iff _ _ _ _).mpr ⟨List.mem_of_mem_erase w,b⟩)
theorem add_natD (x : Fin n) (a b : Nat) :
    x+Fin.ofNat n (a+b) = x+Fin.ofNat n a+Fin.ofNat n b := by
  rw [assoc]
  exact congrArg (fun u => x+u) (Fin.ext (Nat.add_mod _ _ _))
theorem offset_iff (x y : Fin n) (a b : Nat) (h : a+b<n) :
    meetsPool (x,a) (y,b) ↔ clk x (y+Fin.ofNat n b) ≤ a+b := by
  constructor
  · rintro ⟨i,j,hi,hj,p⟩
    change i≤a at hi
    change j≤b at hj
    change x+Fin.ofNat n i=y+Fin.ofNat n j at p
    have q : y+Fin.ofNat n b=x+Fin.ofNat n (i+(b-j)) := by
      rw [add_natD,p,← add_natD,Nat.add_sub_of_le hj]
    rw [q,clk_step,show clk x x=0 by simp [clk],Nat.zero_add,Nat.mod_eq_of_lt (by omega)]
    omega
  · intro p
    let u := clk x (y+Fin.ofNat n b)
    change u≤a+b at p
    have q : x+Fin.ofNat n u=y+Fin.ofNat n b := clk_inv _ _
    by_cases e : b≤u
    · refine ⟨u-b,0,show u-b≤a by omega,Nat.zero_le _,?_⟩
      rw [show u=u-b+b from (Nat.sub_add_cancel e).symm,add_natD] at q
      simp only [Fin.ofNat_zero,Fin.add_zero]
      exact ((move _ _ _).mp q).trans (cancel _ _)
    · refine ⟨0,b-u,Nat.zero_le _,show b-u≤b by omega,?_⟩
      have r : x+Fin.ofNat n u=y+Fin.ofNat n (b-u)+Fin.ofNat n u := by
        rw [← add_natD,Nat.sub_add_cancel (by omega),q]
      simp only [Fin.ofNat_zero,Fin.add_zero]
      exact ((move _ _ _).mp r).trans (cancel _ _)
def offsetYes (x y : Fin n) (a b : Nat) : Int :=
  if clk x (y+Fin.ofNat n b) ≤ a+b then 1 else 0
omit [NeZero n] in
theorem count_first (k : Nat) (h : k≤n) :
    S (n:=n) (fun i => if i.val<k then 1 else 0) = k := by
  induction k with
  | zero => simp [scon]
  | succ k ih =>
    let x : Fin n := ⟨k,h⟩
    have a (i : Fin n) : (if i.val<k+1 then (1:Int) else 0) =
        (if i.val<k then 1 else 0)+hit i x*1 := by
      simp only [hit,Fin.ext_iff,x]
      grind
    simp only [a,sadd,ih (by omega)]
    rw [pick x (fun _ => 1)]
    omega
theorem contact_translations (x y : Fin n) (a b : Nat) (h : a+b<n) :
    S (fun t => offsetYes x (y+t) a b) = ((a+b+1:Nat):Int) := by
  let F : Profile n := fun z => if z.val<a+b+1 then 1 else 0
  let d := y+Fin.ofNat n b+inv x
  have p (t) : offsetYes x (y+t) a b = F (t+d) := by
    unfold offsetYes clk F d
    rw [comm y t,assoc t y,assoc t]
    simp [Nat.lt_succ_iff]
  simp only [p]
  rw [shift]
  exact count_first _ h
def flipD (x y : Fin n) (a b u v : Nat) :=
  a+b=u+v ∧ x+Fin.ofNat n u=y+Fin.ofNat n b ∧
    y+Fin.ofNat n v=x+Fin.ofNat n a ∧ meetsPool (x,u) (y,v)
theorem exchange_unique (x y : Fin n) (a b : Nat) (s : a+b<n)
    (m : meetsPool (x,a) (y,b)) :
    ∃ u v, flipD x y a b u v ∧ flipD x y u v a b ∧
      ∀ i j, flipD x y a b i j → i=u ∧ j=v := by
  obtain ⟨i,j,h,k,p⟩ := m
  change i≤a at h
  change j≤b at k
  change x+Fin.ofNat n i=y+Fin.ofNat n j at p
  let u := i+(b-j)
  let v := j+(a-i)
  have e : x+Fin.ofNat n u=y+Fin.ofNat n b := by
    unfold u
    rw [add_natD,p,← add_natD,Nat.add_sub_of_le k]
  have f : y+Fin.ofNat n v=x+Fin.ofNat n a := by
    unfold v
    rw [add_natD,← p,← add_natD,Nat.add_sub_of_le h]
  have g : a+b=u+v := by unfold u v; omega
  have r : meetsPool (x,u) (y,v) := ⟨i,j,show i≤u by unfold u; omega,
    show j≤v by unfold v; omega,p⟩
  refine ⟨u,v,⟨g,e,f,r⟩,⟨g.symm,f.symm,e.symm,i,j,h,k,p⟩,?_⟩
  rintro l t ⟨w,z,_⟩
  have eq := congrArg (clk x) (z.trans e.symm)
  rw [clk_step,clk_step,show clk x x=0 by simp [clk],Nat.zero_add,Nat.zero_add,
    Nat.mod_eq_of_lt (show l<n by omega),Nat.mod_eq_of_lt (show u<n by omega)] at eq
  omega
theorem counted_interval (r : Fin n) (p q : Fin n × Nat)
    (e : clk r p.1+p.2<n) (f : clk r q.1+q.2<n)
    (h : clk r p.1+p.2≤clk r q.1+q.2) :
    meetsPool p q ↔ ∃ i, i≤q.2 ∧ q.1+Fin.ofNat n i=p.1+Fin.ofNat n p.2 ∧
      (i<q.2 ∨ (i=q.2 ∧ clk r p.1+p.2=clk r q.1+q.2)) := by
  rw [contact_clock _ _ _ e f h]
  have a := closed_clock r q f (p.1+Fin.ofNat n p.2)
  rw [clk_step,Nat.mod_eq_of_lt e] at a
  constructor
  · intro l
    obtain ⟨i,hi,t⟩ := a.mpr ⟨l,h⟩
    have u := congrArg (clk r) t
    rw [clk_step,clk_step,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt e] at u
    exact ⟨i,hi,t,by omega⟩
  · rintro ⟨i,hi,t,_⟩
    exact (a.mp ⟨i,hi,t⟩).1
theorem count_all_contacts (a : Times) (xs ts ys : List Nat) (o : orderedD ts)
    (sz : xs.length=ts.length) (m : ys ∈ schedules a xs ts) :
    2*((schedules a xs ts).length-1) ≤ (schedules a xs ts).length * contactsD a ys ts ∧
    (2*((schedules a xs ts).length-1) = (schedules a xs ts).length * contactsD a ys ts ↔
       contactsD a ys ts ≤ 1) := by
  rw [schedule_contacts _ _ _ _ o sz m,schedule_size _ _ _ o (schedule_prefix _ _ _ _ o m)]
  exact contact_bound _
theorem interaction_bound (n : Nat) (bs : Blocks) :
    let r := sigma bs List.length
    let s := sigma bs (res n)
    2*pairSum n bs+r+2*s ≤ r*r+2*r*s := by
  induction bs with
  | nil => simp [sigma,pairSum]
  | cons b bs ih =>
    have l : b.length+2*res n b ≤ b.length*b.length+2*b.length*res n b := by
      cases b with
      | nil => simp [res]
      | cons b bs =>
        rw [List.length_cons]
        simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
        omega
    have u (f : Block → Nat) : sigma (b::bs) f = f b + sigma bs f := by simp [sigma]
    simp only [pairSum,u,cross_sum]
    dsimp only at ih
    grind
theorem direct_upperD (n r s : Nat) (w : Block → Nat) (bs : Blocks) (hr : sigma bs List.length=r) :
    let m := directPair n w s bs
    2*m.2+(r+2*s)*m.1 ≤ (r*r+2*r*s)*m.1 := by
  unfold directPair
  split
  · rename_i e
    have h := interaction_bound n bs
    rw [hr,e] at h
    have a := Nat.mul_le_mul_right (blockMass n w bs) h
    dsimp only
    grind
  · simp
theorem partition_upperD (n : Nat) (hn : 0<n) (w : Block → Nat) (xs : Block)
    (h : xs ≠ []) (s r : Nat) (hr : xs.length=r) :
    let m := sumPairs (partitions xs.length xs) (unscaled n w s)
    2*n*m.2+(r+2*s)*m.1 ≤ (r*r+2*r*s)*m.1 := by
  let ps := partitions xs.length xs
  have all (L : List Blocks) (u : ∀ b ∈ L, b ∈ ps) :
      let t := sumPairs L (directPair n w s)
      2*t.2+(r+2*s)*t.1 ≤ (r*r+2*r*s)*t.1 := by
    induction L with
    | nil => simp [sumPairs,sigma]
    | cons b L ih =>
      have a := ih (fun v hv => u v (by simp [hv]))
      have z := direct_upperD n r s w b ((parts_data n _ xs b (u b (by simp))).1.trans hr)
      dsimp only at a z
      rw [pair_cons]
      simp only [plusPair,Nat.mul_add]
      grind
  have q := all ps (fun _ p => p)
  have ne (b) (u : b ∈ ps) : b ≠ [] := by
    intro e
    have z := (parts_data n _ xs b u).1
    subst b
    exact h (List.length_eq_zero_iff.mp z.symm)
  rw [scale_sum _ _ _ _ ne] at q
  dsimp only [ps] at q
  dsimp only
  apply Nat.le_of_mul_le_mul_left _ hn
  simp only [Nat.pow_succ,Nat.pow_zero] at q
  grind
def meetList (p : Fin n × Nat) (w : Walks n) :=
  w.filter (fun q => offsetYes p.1 q.1 p.2 q.2 == 1)
def totalMeet : Walks n → Nat
  | [] => 0
  | p::w => (meetList p w).length + totalMeet w
theorem pair_in_list (p q : Fin n × Nat) (w : Walks n) (h : p.2+q.2<n) :
    q ∈ meetList p w ↔ q ∈ w ∧ meetsPool p q := by
  obtain ⟨x,a⟩ := p
  obtain ⟨y,b⟩ := q
  change a+b<n at h
  simp [meetList,offsetYes,offset_iff x y a b h]
theorem counted_list (p : Fin n × Nat) (w : Walks n) (r : Fin n)
    (a : clk r p.1+p.2<n) (b : ∀ q ∈ w, clk r q.1+q.2<n)
    (h : ∀ q ∈ w, clk r p.1+p.2≤clk r q.1+q.2)
    (m : ∀ q ∈ w, p.2+q.2<n) :
    (meetList p w).length =
      (w.filter (fun q => decide (clk r q.1 ≤ clk r p.1+p.2))).length := by
  unfold meetList
  have eq : ∀ q ∈ w, (offsetYes p.1 q.1 p.2 q.2 == 1) = decide (clk r q.1 ≤ clk r p.1+p.2) := by
    intro q e
    have u := (offset_iff p.1 q.1 p.2 q.2 (m q e)).symm.trans
      (contact_clock r p q a (b q e) (h q e))
    simp [offsetYes,u]
    split <;> simp_all
  rw [List.filter_congr eq]
omit [NeZero n] in
theorem unit_le_mass (x : Nat) (l : List Nat) (p : x ∈ l) : x≤l.sum := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp p with rfl|h
    · omega
    · have := ih h
      omega
theorem contact_index (r : Fin n) (A : Nat → Fin n) (ys : List Nat) (w : Walks n)
    (s : span w<n) (e : w.map Prod.fst=ys.map A)
    (a : ∀ p ∈ w, clk r p.1+p.2<n) (h : orderedD ((ends w).map (clk r))) :
    totalMeet w = contactsD (clk r ∘ A) ys ((ends w).map (clk r)) := by
  induction w generalizing ys with
  | nil =>
    cases ys <;> first | rfl | contradiction
  | cons p w ih =>
    obtain ⟨x,k⟩ := p
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at e
      obtain ⟨rfl,e⟩ := e
      have aw (p) (hp : p ∈ w) := a p (List.mem_cons_of_mem _ hp)
      have b : clk r (A y)+k<n := a (A y,k) List.mem_cons_self
      have z : ends ((A y,k)::w) = (A y+Fin.ofNat n k)::ends w := rfl
      rw [z,List.map_cons,clk_step,Nat.mod_eq_of_lt b] at h
      obtain ⟨o,u⟩ := List.pairwise_cons.mp h
      have m : k+span w<n := by simpa only [span,List.map_cons,List.sum_cons] using s
      have g (p : Fin n × Nat) (hp : p ∈ w) : clk r (A y)+k≤clk r p.1+p.2 := by
        have l : p.1+Fin.ofNat n p.2 ∈ ends w := List.mem_map.mpr ⟨p,hp,rfl⟩
        have q := o _ (List.mem_map.mpr ⟨_,l,rfl⟩)
        rwa [clk_step,Nat.mod_eq_of_lt (aw _ hp)] at q
      have f (p : Fin n × Nat) (hp : p ∈ w) : k+p.2<n := by
        have t : p.2≤span w := unit_le_mass _ _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
        omega
      rw [totalMeet,z,List.map_cons,clk_step,Nat.mod_eq_of_lt b,contactsD,
        ih _ (by omega) e aw u,counted_list _ _ _ b aw g f]
      have d := congrArg (fun l => (l.filter fun x => decide (clk r x≤clk r (A y)+k)).length) e
      simp only [List.filter_map,List.length_map,Function.comp_def] at d
      exact congrArg (fun i => i+_) d
end Circle
namespace Circle
variable {V E A : Type} {n : Nat} [NeZero n]
noncomputable def markSV (P : Prop) : Int :=
  @ite Int P (Classical.propDecidable P) 1 0
theorem yesSV {P : Prop} (p : P) : markSV P = 1 := by
  exact ite_eq_left p
theorem noSV {P : Prop} (p : ¬P) : markSV P = 0 := by
  exact ite_eq_right p
theorem congrSV {P Q : Prop} (h : P ↔ Q) : markSV P = markSV Q := by
  rw [propext h]
theorem singleSV (xs : List A) (P : A → Prop)
    (nd : xs.Nodup) (a : A) (ha : a ∈ xs) (p : P a)
    (u : ∀ b ∈ xs, P b → b=a) :
    tot xs (fun b => markSV (P b)) = 1 := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    obtain ⟨r,s⟩ := List.nodup_cons.mp nd
    rw [tc]
    by_cases h : a=b
    · subst b
      have aux (l : List A) (z : ∀ b ∈ l, ¬ P b) :
          tot l (fun b => markSV (P b)) = 0 := by
        induction l with
        | nil => rfl
        | cons c l hl => rw [tc,noSV (z c (by simp)),hl (fun t m => z t (by simp [m])),Int.zero_add]
      rw [yesSV p,aux,Int.add_zero]
      intro c m q
      have := u c (by simp [m]) q
      subst c
      contradiction
    · rw [noSV (show ¬P b from fun k => h (u b (by simp) k).symm),Int.zero_add]
      exact ih s ((List.mem_cons.mp ha).resolve_left h) (fun c m => u c (by simp [m]))
omit [NeZero n] in
theorem commuteSV (l : List A) (f : A → Fin n → Int) :
    tot l (fun a => S (f a)) = S (fun i => tot l (fun a => f a i)) := by
  induction l with
  | nil => simp [scon]
  | cons a l ih => rw [tc,ih]; simp only [tc,sadd]
def pinSV (P : (V → Fin n) → Prop) (free : List V) (g f : V → Fin n)
    (keys : List V) :=
  P f ∧ ∀ x ∈ keys, x ∉ free → f x = g x
omit [NeZero n] in
theorem countSV (l : List (V → Fin n)) (nd : l.Nodup) (all : ∀ f, f ∈ l)
    (P : (V → Fin n) → Prop) (keys : List V)
    (unique : ∀ g : V → Fin n, ∃ a, pinSV P [] g a keys ∧
      ∀ f, pinSV P [] g f keys → f=a)
    (free : List V) (nod : free.Nodup) (sub : free ⊆ keys) (g : V → Fin n) :
    tot l (fun f => markSV (pinSV P free g f keys)) = (n : Int)^free.length := by
  classical
  induction free generalizing g with
  | nil =>
    obtain ⟨a,p,u⟩ := unique g
    rw [List.length_nil,Int.pow_zero]
    exact singleSV l _ nd a (all a) p (fun f _ => u f)
  | cons x xs ih =>
    obtain ⟨nx,dx⟩ := List.nodup_cons.mp nod
    let gi := fun (i : Fin n) (y : V) => if y=x then i else g y
    have eq (f : V → Fin n) (i : Fin n) :
        pinSV P xs (gi i) f keys ↔ f x=i ∧ pinSV P (x::xs) g f keys := by
      constructor
      · rintro ⟨a,b⟩
        refine ⟨by simpa [gi] using b x (sub (by simp)) nx,a,?_⟩
        intro y m ny
        simp only [List.mem_cons,not_or] at ny
        simpa [gi,ny.1] using b y m ny.2
      · rintro ⟨e,a,b⟩
        refine ⟨a,?_⟩
        intro y m ny
        by_cases h : y=x
        · simp [gi,h,e]
        · simp [gi,h,b y m (by simp [h,ny])]
    have localEq (f : V → Fin n) :
        markSV (pinSV P (x::xs) g f keys) =
          S (fun i => markSV (pinSV P xs (gi i) f keys)) := by
      have z (i : Fin n) :
          markSV (pinSV P xs (gi i) f keys) =
            hit i (f x) * markSV (pinSV P (x::xs) g f keys) := by
        rw [congrSV (eq f i)]
        by_cases h : i=f x
        · simp [hit,h]
        · rw [noSV (fun k => h k.1.symm)]; simp [hit,h]
      simp only [z]
      exact (pick (f x) (fun _ => markSV (pinSV P (x::xs) g f keys))).symm
    change tot l (fun f => markSV (pinSV P (x::xs) g f keys)) = _
    simp only [localEq]
    rw [commuteSV]
    have e := ih dx (fun _ m => sub (List.mem_cons_of_mem _ m))
    simp only [e,scon,List.length_cons,Int.pow_succ,Int.mul_comm]
def linkSV (t h : E → V) (x y : V) := ∃ w, traceWalk t h x w y
def reversesSV (t h : E → V) := ∀ x y, linkSV t h x y → linkSV t h y x
theorem joinSV (t h : E → V) {x y z : V} (a : linkSV t h x y) (b : linkSV t h y z) :
    linkSV t h x z := by
  obtain ⟨p,u⟩ := a
  obtain ⟨q,v⟩ := b
  exact ⟨p++q,(trace_join _ _ _ _ _ _).mpr ⟨_,u,v⟩⟩
theorem reverseSV (t h : E → V) (es : List E) (all : ∀ e, e ∈ es)
    (b : balanced t h es) : reversesSV t h := by
  rintro x y ⟨w,p⟩
  have closed (e : E) (_ : e ∈ es) (a : linkSV t h y (t e)) :
      linkSV t h y (h e) := joinSV _ _ a ⟨[e],by simp [traceWalk]⟩
  have aux (u v : V) (l : List E) (q : traceWalk t h u l v)
      (a : linkSV t h y v) : linkSV t h y u := by
    induction l generalizing u with
    | nil => rwa [show u=v from q]
    | cons e l ih =>
      rw [traceWalk] at q
      rw [q.1]
      exact (flux_closed t h es _ closed b e (all e)).mpr (ih _ q.2)
  exact aux x y w p ⟨[],rfl⟩
def rootsSV (t h : E → V) (keys : List V) :=
  keys.Nodup ∧ (∀ x ∈ keys, ∀ y ∈ keys, linkSV t h x y → x=y) ∧
    ∀ z, ∃ x ∈ keys, linkSV t h x z
theorem roots_existSV (t h : E → V) (rev : reversesSV t h)
    (vs : List V) (all : ∀ x, x∈vs) (anchor : V) :
    ∃ free, rootsSV t h (anchor::free) := by
  classical
  suffices ∀ l : List V, ∃ free : List V, (anchor::free).Nodup ∧
      (∀ x ∈ anchor::free, ∀ y ∈ anchor::free, linkSV t h x y → x=y) ∧
      ∀ z ∈ l, ∃ x ∈ anchor::free, linkSV t h x z by
    obtain ⟨l,d,e,q⟩ := this vs
    exact ⟨l,d,e,fun z => q z (all z)⟩
  intro l
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons v l ih =>
    obtain ⟨f,d,e,q⟩ := ih
    by_cases a : ∃ x ∈ anchor::f, linkSV t h x v
    · exact ⟨f,d,e,by simpa using And.intro a q⟩
    have fresh (x) (m : x ∈ anchor::f) : ¬ linkSV t h x v := fun b => a ⟨x,m,b⟩
    have nv : v ∉ anchor::f := fun m => fresh _ m ⟨[],rfl⟩
    have mem (x) : x ∈ anchor::v::f ↔ x=v ∨ x ∈ anchor::f := by
      simp only [List.mem_cons]; constructor <;> rintro (rfl|rfl|h) <;> simp [*]
    refine ⟨v::f,?_,?_,?_⟩
    · simp only [List.nodup_cons,List.mem_cons,not_or] at d nv ⊢
      exact ⟨⟨Ne.symm nv.1,d.1⟩,nv.2,d.2⟩
    · intro x hx y hy p
      rcases (mem x).mp hx with rfl|u <;> rcases (mem y).mp hy with rfl|w
      · rfl
      · exact False.elim (fresh _ w (rev _ _ p))
      · exact False.elim (fresh _ u p)
      · exact e _ u _ w p
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ⟨_,(mem _).mpr (.inl rfl),[],rfl⟩
      obtain ⟨x,hx,p⟩ := q _ m
      exact ⟨x,(mem _).mpr (.inr hx),p⟩
theorem rootedSV (t h : E → V) (d : E → Fin n)
    (rev : reversesSV t h) (test : simpleTest t h d)
    (keys : List V) (c : rootsSV t h keys) (g : V → Fin n) :
    ∃ a, pinSV (respects t h d) [] g a keys ∧
      ∀ f, pinSV (respects t h d) [] g f keys → f=a := by
  let r := fun v => Classical.choose (c.2.2 v)
  have start (v) : r v ∈ keys ∧ linkSV t h (r v) v := Classical.choose_spec (c.2.2 v)
  let path := fun v => Classical.choose (start v).2
  have ok (v) : traceWalk t h (r v) (path v) v := Classical.choose_spec (start v).2
  have same (v u : V) (m : u ∈ keys) (w : List E) (e : traceWalk t h u w v) :
      g u + gainSum d w = g (r v) + gainSum d (path v) := by
    have z : u = r v := c.2.1 _ m _ (start v).1
      (joinSV _ _ ⟨w,e⟩ (rev _ _ (start v).2))
    subst u
    obtain ⟨l,p⟩ := rev _ _ (start v).2
    have y := closed_zero t h d test (w++l) _
      ((trace_join _ _ _ _ _ _).mpr ⟨_,e,p⟩)
    have x := closed_zero t h d test (path v++l) _
      ((trace_join _ _ _ _ _ _).mpr ⟨_,ok v,p⟩)
    rw [gain_append] at x y
    rw [(move _ _ _).mp x,(move _ _ _).mp y]
  refine ⟨fun v => g (r v) + gainSum d (path v),⟨?_,?_⟩,?_⟩
  · intro e
    have a := same (h e) _ (start (t e)).1 (path (t e)++[e])
      ((trace_join _ _ _ _ _ _).mpr ⟨_,ok _,by simp [traceWalk]⟩)
    simpa only [gain_append,gainSum,Fin.add_zero,assoc] using a.symm
  · intro v m _
    simpa only [gainSum,Fin.add_zero] using (same v v m [] rfl).symm
  · rintro f ⟨p,q⟩
    funext v
    rw [propagate t h d f p (r v) v _ (ok v),q _ (start v).1 (by simp)]
theorem count_graphSV (t h : E → V) (d : E → Fin n) (rev : reversesSV t h)
    (anchor : V) (free : List V) (c : rootsSV t h (anchor::free))
    (l : List (V → Fin n)) (nd : l.Nodup) (all : ∀ f, f∈l) :
    tot l (fun f => markSV (respects t h d f ∧ f anchor=0)) =
      markSV (simpleTest t h d) * (n : Int)^free.length := by
  by_cases test : simpleTest t h d
  · rw [yesSV test,Int.one_mul]
    have a := countSV l nd all _ _ (rootedSV t h d rev test _ c) free
      (List.nodup_cons.mp c.1).2 (fun _ m => List.mem_cons_of_mem _ m) (fun _ => 0)
    refine Eq.trans ?_ a
    unfold tot
    congr 1
    apply List.map_congr_left
    intro f _
    apply congrSV
    simp [pinSV,(List.nodup_cons.mp c.1).1]
    exact fun _ _ _ m e => (e m).elim
  · rw [noSV test,Int.zero_mul]
    have z (f : V → Fin n) : ¬(respects t h d f ∧ f anchor=0) := by
      intro p
      apply test
      intro x w hw _
      have e := propagate t h d f p.1 x x w hw
      rw [comm] at e
      exact ((move _ _ _).mp e.symm).trans (ai _)
    simp only [fun f => noSV (z f)]
    clear all nd
    induction l <;> simp_all only [tn,tc,Int.zero_add]
def subsSV : List A → List (List A)
  | [] => [[]]
  | x::xs => subsSV xs ++ (subsSV xs).map (x::·)
theorem sizeSV (xs : List A) : (subsSV xs).length = 2^xs.length := by
  induction xs <;> simp_all [subsSV,Nat.pow_succ] <;> omega
theorem sumDiffSV (xs : List A) (u v : A → Int) :
    tot xs (fun x => u x - v x) = tot xs u - tot xs v := by
  induction xs <;> simp_all only [tc,tn] <;> omega
theorem expandSV (xs : List A) (f : List A → Int) :
    tot (subsSV xs) (fun ys => (-1:Int)^ys.length * f ys) =
      (match xs with
      | [] => f []
      | a::as => tot (subsSV as) (fun ys => (-1:Int)^ys.length * f ys)
            - tot (subsSV as) (fun ys => (-1:Int)^ys.length * f (a::ys))) := by
  cases xs with
  | nil => simp [subsSV]
  | cons a as =>
    simp only [tot,subsSV,List.map_append,List.sum_append,List.map_map,Function.comp_def,
      List.length_cons,Int.pow_succ,Int.mul_neg,Int.mul_one,Int.neg_mul]
    have aux (l : List (List A)) :
        (l.map (fun ys => -((-1:Int)^ys.length * f (a::ys)))).sum =
          -(l.map (fun ys => (-1:Int)^ys.length * f (a::ys))).sum := by
      induction l <;> simp_all <;> omega
    rw [aux]
    omega
theorem ieSV (l : List V) (P : V → Prop) (bad : A → V → Prop) (xs : List A) :
    tot l (fun f => markSV (P f ∧ ∀ a ∈ xs, ¬bad a f)) =
      tot (subsSV xs) (fun ys => (-1:Int)^ys.length *
        tot l (fun f => markSV (P f ∧ ∀ a ∈ ys, bad a f))) := by
  induction xs generalizing P with
  | nil => simp [subsSV]
  | cons a as ih =>
    have split (f : V) :
        markSV (P f ∧ ∀ b ∈ a::as, ¬bad b f) =
        markSV (P f ∧ ∀ b ∈ as, ¬bad b f) -
          markSV ((P f ∧ bad a f) ∧ ∀ b ∈ as, ¬bad b f) := by
      by_cases e : bad a f
      · simp [e,noSV (P:=False) id]
      · simp [e,noSV (P:=False) id]
    simp only [split]
    rw [sumDiffSV,ih,ih,expandSV (a::as)]
    simp [and_assoc]
abbrev edgesSV (E : Type) (ys : List A) := Sum E ({a // a ∈ ys} × Bool)
def endSV (t : E → V) (u v : A → V) (ys : List A) : edgesSV E ys → V
  | .inl e => t e
  | .inr (a,b) => if b then u a.val else v a.val
def dispSV (d : E → Fin n) (ys : List A) : edgesSV E ys → Fin n
  | .inl e => d e
  | .inr _ => 0
theorem respectSV (t h : E → V) (d : E → Fin n) (u v : A → V)
    (ys : List A) (f : V → Fin n) :
    respects (endSV t u v ys) (endSV h v u ys) (dispSV d ys) f ↔
    respects t h d f ∧ ∀ a ∈ ys, f (u a) = f (v a) := by
  constructor
  · exact fun k => ⟨fun e => k (.inl e), fun a m => by
      simpa [endSV,dispSV] using k (.inr (⟨a,m⟩,false))⟩
  · rintro ⟨k,l⟩ (e|⟨a,b⟩)
    · exact k e
    · cases b <;> simp [endSV,dispSV,l _ a.property]
theorem injectSV (t h : E → V) (u v : A → V)
    (ys : List A) (x y : V) (r : linkSV t h x y) :
    linkSV (endSV t u v ys) (endSV h v u ys) x y := by
  obtain ⟨w,p⟩ := r
  refine ⟨w.map Sum.inl,?_⟩
  induction w generalizing x with
  | nil => exact p
  | cons e w ih =>
    rw [traceWalk] at p
    exact ⟨p.1,ih _ p.2⟩
theorem reversibleSV (t h : E → V) (rev : reversesSV t h)
    (u v : A → V) (ys : List A) : reversesSV (endSV t u v ys) (endSV h v u ys) := by
  rintro x y ⟨w,p⟩
  induction w generalizing x with
  | nil => exact ⟨[],(show x=y from p).symm⟩
  | cons e w ih =>
    rw [traceWalk] at p
    refine joinSV _ _ (ih _ p.2) ?_
    rw [p.1]
    rcases e with e|⟨a,b⟩
    · exact injectSV _ _ _ _ _ _ _ (rev _ _ ⟨[e],by simp [traceWalk,endSV]⟩)
    · exact ⟨[.inr (a,!b)],by cases b <;> simp [traceWalk,endSV]⟩
theorem sieveSV (t h : E → V) (d : E → Fin n) (rev : reversesSV t h)
    (u v : A → V) (xs : List A) (anchor : V) (free : List A → List V)
    (c : ∀ ys ∈ subsSV xs, rootsSV (endSV t u v ys) (endSV h v u ys) (anchor::free ys))
    (l : List (V → Fin n)) (nd : l.Nodup) (all : ∀ f, f∈l) :
    tot l (fun f => markSV ((respects t h d f ∧ f anchor=0) ∧
      ∀ a ∈ xs, f (u a) ≠ f (v a))) =
    tot (subsSV xs) (fun ys => (-1:Int)^ys.length *
      (markSV (simpleTest (endSV t u v ys) (endSV h v u ys) (dispSV d ys)) *
        (n : Int)^(free ys).length)) := by
  rw [ieSV l (fun f => respects t h d f ∧ f anchor=0) (fun a f => f (u a) = f (v a)) xs]
  unfold tot
  congr 1
  apply List.map_congr_left
  intro ys m
  rw [← count_graphSV _ _ _ (reversibleSV _ _ rev _ _ _) _ _ (c _ m) l nd all]
  unfold tot
  simp only [respectSV,and_assoc,and_left_comm,and_comm]
theorem supergraphSV (t h : E → V) (u v : A → V) (ys : List A)
    (a b : List V) (ca : rootsSV t h a)
    (cb : rootsSV (endSV t u v ys) (endSV h v u ys) b)
    (rev : reversesSV t h) :
    b.length ≤ a.length ∧
    (b.length = a.length → ∀ z ∈ ys, linkSV t h (u z) (v z)) := by
  classical
  let r := fun x => Classical.choose (ca.2.2 x)
  have spec (x) : r x ∈ a ∧ linkSV t h (r x) x := Classical.choose_spec (ca.2.2 x)
  have conn (x y) (e : r x = r y) : linkSV t h x y := by
    have p := (spec x).2
    rw [e] at p
    exact joinSV _ _ (rev _ _ p) (spec y).2
  have dn : (b.map r).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ cb.1
    intro x y hx hy q e
    exact q (cb.2.1 _ hx _ hy (injectSV _ _ _ _ _ _ _ (conn x y e)))
  have sub : b.map r ⊆ a := by
    intro x m
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
    exact (spec y).1
  refine ⟨by simpa using dn.length_le_of_subset sub,?_⟩
  intro he z m
  have get (p : V) : ∃ x ∈ b, r x = r p := by
    apply List.mem_map.mp
    apply Classical.byContradiction
    intro no
    have e := (List.nodup_cons.mpr ⟨no,dn⟩).length_le_of_subset
      (show (r p)::b.map r ⊆ a from List.cons_subset.mpr ⟨(spec p).1,sub⟩)
    simp [he] at e
    omega
  obtain ⟨x,mx,px⟩ := get (u z)
  obtain ⟨y,my,py⟩ := get (v z)
  have q := cb.2.1 x mx y my (joinSV _ _ (injectSV _ _ _ _ _ _ _ (conn _ _ px))
    (joinSV _ _ ⟨[.inr (⟨z,m⟩,true)],by simp [traceWalk,endSV]⟩
      (injectSV _ _ _ _ _ _ _ (conn _ _ py.symm))))
  subst y
  exact conn _ _ (px.symm.trans py)
end Circle
namespace Circle
variable {α : Type}
def orbitSpl (p : α → α) (x y : α) :=
  ∀ F : α → Prop, F x → (∀ z, F z → F (p z)) → F y
theorem orbit_reflSpl (p : α → α) (x : α) : orbitSpl p x x := fun _ h _ => h
theorem orbit_nextSpl (p : α → α) (x : α) : orbitSpl p x (p x) :=
  fun _ h t => t x h
theorem orbit_transSpl {p : α → α} {x y z : α} (a : orbitSpl p x y)
    (b : orbitSpl p y z) : orbitSpl p x z :=
  fun F h t => b F (a F h t) t
theorem invariantSpl (U : List α) (p : α → α) (perm : (U.map p).Perm U)
    (F : α → Prop) (f : ∀ x, F x → F (p x)) (x : α) (hx : x ∈ U) (h : F (p x)) : F x := by
  classical
  let g := fun y => if F y then 1 else 0
  have inc (l : List α) : sigma l g ≤ sigma (l.map p) g := by
    induction l with
    | nil => exact Nat.le_refl 0
    | cons y l ih =>
      have e : g y ≤ g (p y) := by
        by_cases u : F y
        · simp [g,u,f y u]
        · simp [g,u]
      exact Nat.add_le_add e ih
  obtain ⟨v,w,rfl⟩ := List.append_of_mem hx
  have a := inc v
  have b := inc w
  have c := (perm.map g).sum_nat
  apply Classical.byContradiction
  intro q
  simp only [sigma,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at a b c
  rw [show g x = 0 by simp [g,q],show g (p x) = 1 by simp [g,h]] at c
  omega
theorem orbit_symmSpl {U : List α} (all : ∀ x, x ∈ U) {p : α → α}
    (perm : (U.map p).Perm U) {x y : α} (h : orbitSpl p x y) : orbitSpl p y x := by
  refine h (fun z => orbitSpl p z x) (orbit_reflSpl _ _) ?_
  intro z hz
  have r := invariantSpl U p perm (orbitSpl p (p z))
    (fun u a => orbit_transSpl a (orbit_nextSpl _ _)) z (all z) (orbit_reflSpl _ _)
  exact orbit_transSpl r hz
variable [DecidableEq α]
def swapSpl (i j x : α) := if x=i then j else if x=j then i else x
def spliceSpl (p : α → α) (i j : α) := fun x => swapSpl i j (p x)
theorem swap_involSpl (i j x : α) : swapSpl i j (swapSpl i j x) = x := by
  unfold swapSpl
  split <;> simp_all [eq_comm]
theorem splice_involSpl (p : α → α) (i j : α) :
    spliceSpl (spliceSpl p i j) i j = p := funext (fun x => swap_involSpl i j (p x))
omit [DecidableEq α] in
theorem nodup_mapSpl {β : Type} {l : List α} (h : l.Nodup) (p : α → β)
    (f : ∀ x y, p x = p y → x=y) : (l.map p).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_,ih b⟩
    intro m
    obtain ⟨y,k,e⟩ := List.mem_map.mp m
    exact a (f _ _ e ▸ k)
omit [DecidableEq α] in
theorem nodup_permSpl {l k : List α} (a : l.Nodup) (b : k.Nodup)
    (m : ∀ z, z ∈ l ↔ z ∈ k) : l.Perm k := by
  classical
  induction l generalizing k with
  | nil =>
    cases k with
    | nil => exact .nil
    | cons x k => exact False.elim (List.not_mem_nil ((m x).mpr List.mem_cons_self))
  | cons x l ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp a
    have r := List.perm_cons_erase ((m x).mp List.mem_cons_self)
    obtain ⟨w,z⟩ := List.nodup_cons.mp (b.perm r)
    refine List.Perm.trans (.cons _ (ih v z ?_)) r.symm
    intro y
    have q := (m y).trans r.mem_iff
    by_cases e : y=x
    · subst y
      simp [w,u]
    · simpa [e] using q
theorem splice_permSpl {U : List α} (all : ∀ x, x ∈ U) (nd : U.Nodup)
    {p : α → α} (perm : (U.map p).Perm U) (i j : α) :
    (U.map (spliceSpl p i j)).Perm U := by
  change (U.map (swapSpl i j ∘ p)).Perm U
  rw [← List.map_map]
  refine (perm.map _).trans (nodup_permSpl (nodup_mapSpl nd _ ?_) nd ?_)
  · intro x y h
    exact (swap_involSpl i j x).symm.trans ((congrArg (swapSpl i j) h).trans (swap_involSpl _ _ _))
  · intro z
    exact ⟨fun _ => all z,fun _ => List.mem_map.mpr ⟨_,all _,swap_involSpl i j z⟩⟩
def shortSpl (p : α → α) (i j x : α) :=
  ∀ F : α → Prop, F j → (∀ z, p z ≠ i → F (p z) → F z) → F x
omit [DecidableEq α] in
theorem short_pathSpl (p : α → α) {i j : α} (h : orbitSpl p i j) : shortSpl p i j i := by
  apply Classical.byContradiction
  intro m
  have q : ¬shortSpl p i j j := by
    refine h (fun x => ¬shortSpl p i j x) m ?_
    intro x e g
    by_cases a : p x=i
    · exact m (a ▸ g)
    · exact e (fun F b c => c x a (g F b c))
  exact q (fun _ e _ => e)
omit [DecidableEq α] in
theorem short_stepSpl (p : α → α) {i j x : α} (u : shortSpl p i j x) (ne : x ≠ j) :
    p x ≠ i ∧ shortSpl p i j (p x) := by
  have k := u (fun z => z=j ∨ (p z ≠ i ∧ shortSpl p i j (p z))) (.inl rfl)
    (fun z h s => .inr ⟨h, by
      rcases s with e|⟨a,b⟩
      · rw [e]
        exact fun _ t _ => t
      · exact fun F t f => f _ a (b F t f)⟩)
  exact k.resolve_left ne
theorem splice_splitSpl (p : α → α) {i j : α} (ne : i ≠ j) (h : orbitSpl p i j) :
    ¬orbitSpl (spliceSpl p i j) i j := by
  have b := short_pathSpl p h
  intro same
  have r := same (fun z => z ≠ j ∧ shortSpl p i j z) ⟨ne,b⟩ (by
    intro z hz
    obtain ⟨a,c⟩ := short_stepSpl p hz.2 hz.1
    by_cases e : p z=j
    · simpa only [spliceSpl,swapSpl,ite_eq_right a,ite_eq_left e] using And.intro ne b
    · simpa only [spliceSpl,swapSpl,ite_eq_right a,ite_eq_right e] using And.intro e c)
  exact r.1 rfl
theorem splice_mergeSpl {U : List α} (all : ∀ x, x ∈ U) {p : α → α}
    (perm : (U.map p).Perm U) {i j : α} (h : ¬orbitSpl p i j) :
    orbitSpl (spliceSpl p i j) i j := by
  apply Classical.byContradiction
  intro m
  have aux (x : α) (hx : orbitSpl p i x) :
      orbitSpl (spliceSpl p i j) i x ∧ orbitSpl p i x := by
    refine hx (fun z => orbitSpl (spliceSpl p i j) i z ∧ orbitSpl p i z)
      ⟨orbit_reflSpl _ _,orbit_reflSpl _ _⟩ ?_
    intro z hz
    have a := orbit_transSpl hz.1 (orbit_nextSpl _ _)
    have b := orbit_transSpl hz.2 (orbit_nextSpl _ _)
    by_cases u : p z=i
    · exact False.elim (m (by simpa [spliceSpl,swapSpl,u] using a))
    by_cases v : p z=j
    · exact False.elim (h (v ▸ b))
    exact ⟨by simpa [spliceSpl,swapSpl,u,v] using a,b⟩
  obtain ⟨x,_,e⟩ := List.mem_map.mp (perm.mem_iff.mpr (all i))
  have z := orbit_symmSpl all perm (orbit_nextSpl p x)
  rw [e] at z
  have a := orbit_transSpl (aux x z).1 (orbit_nextSpl _ _)
  exact m (by simpa [spliceSpl,swapSpl,e] using a)
theorem splice_toggleSpl {U : List α} (all : ∀ x, x ∈ U) {p : α → α}
    (perm : (U.map p).Perm U) {i j : α} (ne : i ≠ j) :
    orbitSpl (spliceSpl p i j) i j ↔ ¬orbitSpl p i j :=
  ⟨fun a b => splice_splitSpl _ ne b a,splice_mergeSpl all perm⟩
theorem splice_coverSpl (p : α → α) {i j x y : α}
    (h : orbitSpl (spliceSpl p i j) x y) :
    orbitSpl p x y ∨ (orbitSpl p x i ∨ orbitSpl p x j) ∧ (orbitSpl p i y ∨ orbitSpl p j y) := by
  refine h (fun z => orbitSpl p x z ∨ (orbitSpl p x i ∨ orbitSpl p x j) ∧
    (orbitSpl p i z ∨ orbitSpl p j z)) (.inl (orbit_reflSpl _ _)) ?_
  intro z hz
  have a : orbitSpl p x (p z) ∨ (orbitSpl p x i ∨ orbitSpl p x j) ∧
      (orbitSpl p i (p z) ∨ orbitSpl p j (p z)) := by
    rcases hz with e|⟨u,v|v⟩
    · exact .inl (orbit_transSpl e (orbit_nextSpl _ _))
    · exact .inr ⟨u,.inl (orbit_transSpl v (orbit_nextSpl _ _))⟩
    · exact .inr ⟨u,.inr (orbit_transSpl v (orbit_nextSpl _ _))⟩
  unfold spliceSpl swapSpl
  split
  · rename_i e
    exact .inr ⟨a.elim (fun g => .inl (e ▸ g)) And.left,.inr (orbit_reflSpl _ _)⟩
  split
  · rename_i e
    exact .inr ⟨a.elim (fun g => .inr (e ▸ g)) And.left,.inl (orbit_reflSpl _ _)⟩
  exact a
theorem splice_preserveSpl {U : List α} (all : ∀ x, x ∈ U) (nd : U.Nodup)
    {p : α → α} (perm : (U.map p).Perm U) {i j : α} (d : ¬orbitSpl p i j)
    {x y : α} (h : orbitSpl p x y) : orbitSpl (spliceSpl p i j) x y := by
  have a := splice_mergeSpl all perm d
  have b := orbit_symmSpl all (splice_permSpl all nd perm i j) a
  refine h (orbitSpl (spliceSpl p i j) x) (orbit_reflSpl _ _) ?_
  intro z hz
  have r := orbit_transSpl hz (orbit_nextSpl _ _)
  by_cases u : p z=i
  · rw [u]
    exact orbit_transSpl (by simpa [spliceSpl,swapSpl,u] using r) b
  by_cases v : p z=j
  · rw [v]
    exact orbit_transSpl (by simpa [spliceSpl,swapSpl,v,show j≠i by exact fun h => u (v.trans h)] using r) a
  simpa [spliceSpl,swapSpl,u,v] using r
theorem splice_classesSpl {U : List α} (all : ∀ x, x ∈ U) (nd : U.Nodup)
    {p : α → α} (perm : (U.map p).Perm U) {i j : α} (d : ¬orbitSpl p i j)
    (x y : α) : orbitSpl (spliceSpl p i j) x y ↔
    orbitSpl p x y ∨ (orbitSpl p x i ∨ orbitSpl p x j) ∧ (orbitSpl p i y ∨ orbitSpl p j y) := by
  have a := splice_mergeSpl all perm d
  have b := orbit_symmSpl all (splice_permSpl all nd perm i j) a
  have f := fun {u v} (h : orbitSpl p u v) => splice_preserveSpl all nd perm d h
  refine ⟨splice_coverSpl p,?_⟩
  rintro (h|⟨u|u,v|v⟩)
  · exact f h
  · exact f (orbit_transSpl u v)
  · exact orbit_transSpl (f u) (orbit_transSpl a (f v))
  · exact orbit_transSpl (f u) (orbit_transSpl b (f v))
  · exact f (orbit_transSpl u v)
theorem splice_twoSpl {p : α → α} {i j : α} (ne : i ≠ j)
    (one : ∀ x y, orbitSpl p x y) :
    ¬orbitSpl (spliceSpl p i j) i j ∧
    ∀ x, orbitSpl (spliceSpl p i j) i x ∨ orbitSpl (spliceSpl p i j) j x := by
  refine ⟨splice_splitSpl _ ne (one _ _),?_⟩
  intro x
  have h := one i x
  rw [← splice_involSpl p i j] at h
  exact (splice_coverSpl _ h).elim Or.inl And.right
theorem splice_cutsSpl {U : List α} (all : ∀ x, x ∈ U) (nd : U.Nodup)
    {p : α → α} (perm : (U.map p).Perm U) {i j : α} (ne : i ≠ j)
    (h : orbitSpl p i j) (z : α) :
    ¬orbitSpl (spliceSpl p i j) z (p z) ↔ p z=i ∨ p z=j := by
  have f := splice_splitSpl _ ne h
  have g := orbit_symmSpl all (splice_permSpl all nd perm i j)
    (orbit_nextSpl (spliceSpl p i j) z)
  constructor
  · intro k
    by_cases a : p z=i
    · exact .inl a
    by_cases b : p z=j
    · exact .inr b
    exact False.elim (k (by simpa [spliceSpl,swapSpl,a,b] using (orbit_nextSpl (spliceSpl p i j) z)))
  · intro t w
    have m := orbit_transSpl g w
    rcases t with e|e
    · exact f (orbit_symmSpl all (splice_permSpl all nd perm i j)
        (by simpa [spliceSpl,swapSpl,e] using m))
    · exact f (by simpa [spliceSpl,swapSpl,e,Ne.symm ne] using m)
theorem splice_distinctSpl {U : List α} (all : ∀ x, x ∈ U) (nd : U.Nodup)
    {p : α → α} (perm : (U.map p).Perm U) {i j k l : α}
    (a : i ≠ j) (b : k ≠ l) (h : orbitSpl p i j) (g : orbitSpl p k l)
    (distinct : ¬((i=k ∧ j=l) ∨ (i=l ∧ j=k))) :
    ∃ x y, ¬(orbitSpl (spliceSpl p i j) x y ↔ orbitSpl (spliceSpl p k l) x y) := by
  apply Classical.byContradiction
  intro m
  have inside (z : α) (t : z=i ∨ z=j) : z=k ∨ z=l := by
    obtain ⟨x,_,e⟩ := List.mem_map.mp (perm.mem_iff.mpr (all z))
    subst z
    apply (splice_cutsSpl all nd perm b g x).mp
    intro w
    exact m ⟨x,p x,fun r => (splice_cutsSpl all nd perm a h x).mpr t (r.mpr w)⟩
  have u := inside i (.inl rfl)
  have v := inside j (.inr rfl)
  grind
omit [DecidableEq α] in
theorem pair_restSpl {U : List α} (nd : U.Nodup) {i j : α}
    (a : i ∈ U) (b : j ∈ U) (ne : i ≠ j) :
    ∃ l, U.Perm (i::j::l) ∧ i ∉ l ∧ j ∉ l := by
  classical
  have e := List.perm_cons_erase a
  have t : j ∈ U.erase i := (List.mem_cons.mp (e.mem_iff.mp b)).resolve_left (Ne.symm ne)
  have q := e.trans ((List.perm_cons_erase t).cons i)
  obtain ⟨u,v⟩ := List.nodup_cons.mp (nd.perm q)
  exact ⟨_,q,fun x => u (List.mem_cons_of_mem _ x),(List.nodup_cons.mp v).1⟩
omit [DecidableEq α] in
theorem pair_sumSpl {U : List α} (nd : U.Nodup) {i j : α} (a : i ∈ U) (b : j ∈ U)
    (ne : i ≠ j) (g : α → Nat) :
    g i + g j ≤ sigma U g ∧ ∀ u : α → Nat, g i+g j=u i+u j →
      (∀ z, z≠i → z≠j → u z=g z) → sigma U g=sigma U u := by
  obtain ⟨l,h,c,d⟩ := pair_restSpl nd a b ne
  unfold sigma
  rw [(h.map g).sum_nat]
  simp only [List.map_cons,List.sum_cons]
  refine ⟨by omega,?_⟩
  intro u e k
  have f : l.map u=l.map g := List.map_congr_left (fun z hz =>
    k z (fun t => c (t ▸ hz)) (fun t => d (t ▸ hz)))
  rw [(h.map u).sum_nat,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,f]
  omega
variable {n : Nat} [NeZero n]
def switchedSpl (x : α → Fin n) (g : α → Nat) (i j z : α) :=
  if z=i then clk (x i) (x j+Fin.ofNat n (g j))
  else if z=j then clk (x j) (x i+Fin.ofNat n (g i)) else g z
theorem switch_flipSpl (x : α → Fin n) (g : α → Nat) {i j : α} (ne : i ≠ j)
    (lt : g i+g j<n) (meet : meetsPool (x i,g i) (x j,g j)) :
    let u := switchedSpl x g i j
    flipD (x i) (x j) (g i) (g j) (u i) (u j) ∧ switchedSpl x u i j = g := by
  intro u
  obtain ⟨a,b,h,_,_⟩ := exchange_unique _ _ _ _ lt meet
  have m := h.1
  have c (v : Fin n) (t : Nat) (ht : t<n) : clk v (v+Fin.ofNat n t)=t := by
    rw [clk_step,show clk v v=0 by simp [clk],Nat.zero_add,Nat.mod_eq_of_lt ht]
  have p : u i=a := by
    simp only [u,switchedSpl,ite_true,← h.2.1,c _ a (by omega)]
  have q : u j=b := by
    simp only [u,switchedSpl,Ne.symm ne,ite_false,ite_true,← h.2.2.1,c _ b (by omega)]
  refine ⟨by rwa [p,q],?_⟩
  funext z
  by_cases r : z=i
  · subst z
    simp only [switchedSpl,ite_true,q,h.2.2.1,c _ _ (show g i<n by omega)]
  by_cases t : z=j
  · subst z
    simp only [switchedSpl,Ne.symm ne,ite_false,ite_true,p,h.2.1,c _ _ (show g j<n by omega)]
  simp [u,switchedSpl,r,t]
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
    (orbitSpl q i j ↔ ¬orbitSpl p i j) := by
  intro u q
  obtain ⟨h,k⟩ := pair_sumSpl nd (all i) (all j) ne g
  obtain ⟨m,v⟩ := switch_flipSpl x g ne (by omega) meet
  have unchanged (z) (a : z≠i) (b : z≠j) : u z=g z := by simp [u,switchedSpl,a,b]
  refine ⟨splice_permSpl all nd perm i j,(k u m.1 unchanged).symm.trans sum,?_,
    m.2.2.2,v,splice_toggleSpl all perm ne⟩
  intro z
  rw [eq]
  unfold q spliceSpl swapSpl
  split
  · rename_i e
    rw [e]
    exact m.2.2.1.symm
  split
  · rename_i e
    rw [e]
    exact m.2.1.symm
  · rename_i a b
    rw [unchanged _ a b]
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
    (externalSpl (toggleSpl z).1 (toggleSpl z).2 ↔ ¬externalSpl z.1 z.2) := by
  obtain ⟨⟨x,p,g⟩,i,j⟩ := z
  obtain ⟨a,b,d,e⟩ := h
  obtain ⟨l,m⟩ := c
  have ne : i ≠ j := Fin.ne_of_lt l
  obtain ⟨bp,dp,ep,mp,v,w⟩ := switch_matchSpl List.mem_finRange (List.nodup_finRange r)
    A x g p s hs b d e ne m
  refine ⟨⟨a,bp,dp,ep⟩,⟨l,mp⟩,?_,not_congr w⟩
  simp only [toggleSpl,splice_involSpl,v]
def enumeratesSpl {β : Type} (xs : List β) (P : β → Prop) :=
  xs.Nodup ∧ ∀ x, x ∈ xs ↔ P x
omit [NeZero n] [DecidableEq α] in
theorem unique_listSpl (l : List α) : ∃ u, enumeratesSpl u (fun x => x∈l) := by
  classical
  induction l with
  | nil => exact ⟨[],List.nodup_nil,fun _ => Iff.rfl⟩
  | cons a l ih =>
    obtain ⟨u,b,e⟩ := ih
    by_cases h : a ∈ u
    · refine ⟨u,b,?_⟩
      intro x
      simp only [List.mem_cons]
      exact ⟨fun m => .inr ((e x).mp m),fun z =>
        z.elim (fun t => t.symm ▸ h) (e x).mpr⟩
    · exact ⟨a::u,List.nodup_cons.mpr ⟨h,b⟩,fun x => by simp only [List.mem_cons,e]⟩
omit [NeZero n] [DecidableEq α] in
theorem select_listSpl (l : List α) (P : α → Prop) (cover : ∀ x, P x → x∈l) :
    ∃ u, enumeratesSpl u P := by
  classical
  obtain ⟨u,b,e⟩ := unique_listSpl l
  refine ⟨u.filter (fun x => decide (P x)),b.filter _,?_⟩
  intro x
  simp only [List.mem_filter,decide_eq_true_eq,e]
  exact ⟨And.right,fun h => ⟨cover _ h,h⟩⟩
omit [NeZero n] in
theorem table_listSpl {β : Type} (U : List α) (V : List β) (f : α → β) :
    ∃ l : List (α → β), ∀ g : α → β, (∀ x∈U, g x∈V) →
      (∀ x, x∉U → g x=f x) → g∈l := by
  induction U with
  | nil =>
    exact ⟨[f],fun g _ h => by simp [show g=f from funext (fun x => h x (by simp))]⟩
  | cons x U ih =>
    obtain ⟨l,m⟩ := ih
    refine ⟨V.flatMap (fun b => l.map (fun h y => if y=x then b else h y)),?_⟩
    intro g a b
    let h := fun y => if y=x ∧ x∉U then f y else g y
    have u : h∈l := by
      apply m
      · intro y hy
        have d : ¬(y=x ∧ x∉U) := fun z => z.2 (z.1 ▸ hy)
        exact (show h y=g y by simp [h,d]).symm ▸ a y (by simp [hy])
      · intro y hy
        by_cases t : y=x
        · subst y
          simp [h,hy]
        · simp [h,t,b y (by simp [t,hy])]
    refine List.mem_flatMap.mpr ⟨g x,a x (by simp),List.mem_map.mpr ⟨h,u,?_⟩⟩
    funext y
    by_cases t : y=x <;> simp [h,t]
omit [NeZero n] [DecidableEq α] in
theorem product_listSpl {β : Type} (U : List α) (V : List β) :
    ∃ l, enumeratesSpl l (fun z : α × β => z.1 ∈ U ∧ z.2 ∈ V) := by
  apply select_listSpl (U.flatMap (fun x => V.map (fun y => (x,y))))
  rintro ⟨x,y⟩ ⟨h,k⟩
  exact List.mem_flatMap.mpr ⟨x,h,List.mem_map.mpr ⟨y,k,rfl⟩⟩
theorem matches_listSpl (A : Fin r → Nat) (s : Nat) (anchor : Fin r) :
    ∃ ms : List (matchingSpl r n), enumeratesSpl ms (admissibleSpl A s anchor) := by
  obtain ⟨xs,hx⟩ := table_listSpl (List.finRange r) (List.finRange n) (fun _ => 0)
  obtain ⟨ps,hp⟩ := table_listSpl (List.finRange r) (List.finRange r) id
  obtain ⟨gs,hg⟩ := table_listSpl (List.finRange r) (List.range (s+1)) (fun _ => 0)
  obtain ⟨ls,_,hl⟩ := product_listSpl ps gs
  obtain ⟨ms,_,hm⟩ := product_listSpl xs ls
  apply select_listSpl ms
  rintro ⟨x,p,g⟩ ⟨_,_,e,_⟩
  have v (i : Fin r) (h : i ∉ List.finRange r) : False := h (List.mem_finRange _)
  apply (hm _).mpr
  refine ⟨hx x (fun _ _ => List.mem_finRange _) (fun i h => (v i h).elim),
    (hl _).mpr ⟨hp p (fun _ _ => List.mem_finRange _) (fun i h => (v i h).elim),
      hg g ?_ (fun i h => (v i h).elim)⟩⟩
  intro i hi
  have b : g i ≤ sigma (List.finRange r) g := unit_le_mass _ _ (List.mem_map.mpr ⟨_,hi,rfl⟩)
  change sigma (List.finRange r) g = s at e
  rw [List.mem_range]
  omega
theorem contacts_listSpl (m : matchingSpl r n) :
    ∃ cs, enumeratesSpl cs (contactSpl m) := by
  obtain ⟨ps,_,e⟩ := product_listSpl (List.finRange r) (List.finRange r)
  exact select_listSpl ps _ (fun x _ => (e x).mpr ⟨List.mem_finRange _,List.mem_finRange _⟩)
omit [NeZero n] [DecidableEq α] in
theorem map_localSpl (l : List α) (nd : l.Nodup) (f : α → α)
    (h : ∀ x ∈ l, f (f x)=x) : (l.map f).Nodup := by
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ nd
  intro x y a b e t
  exact e ((h x a).symm.trans ((congrArg f t).trans (h y b)))
omit [NeZero n] [DecidableEq α] in
theorem half_involSpl (l : List α) (nd : l.Nodup) (f : α → α) (b : α → Bool)
    (h : ∀ x∈l, f x∈l ∧ f (f x)=x ∧ b (f x)=(!b x)) :
    l.length=2*(l.filter b).length := by
  have p : (l.map f).Perm l := by
    refine nodup_permSpl (map_localSpl l nd f (fun x hx => (h x hx).2.1)) nd ?_
    intro y
    constructor
    · intro m
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
      exact (h x hx).1
    · intro m
      exact List.mem_map.mpr ⟨f y,(h y m).1,(h y m).2.1⟩
  have eq := (p.filter b).length_eq
  rw [List.filter_map,List.length_map,List.filter_congr
    (show ∀ x ∈ l, (b ∘ f) x=(!b x) from fun x hx => (h x hx).2.2)] at eq
  have count (u : List α) : u.length=(u.filter b).length+(u.filter (fun x => !b x)).length := by
    induction u with
    | nil => rfl
    | cons x u ih =>
      cases e : b x <;> simp [e] <;> omega
  have := count l
  omega
omit [NeZero n] [DecidableEq α] in
theorem marked_listSpl {β : Type} (l : List α) (P : α → Prop) (g : α → List β)
    (Q : α → β → Prop) (e : enumeratesSpl l P) (h : ∀ x∈l, enumeratesSpl (g x) (Q x)) :
    enumeratesSpl (l.flatMap (fun x => (g x).map (fun y => (x,y))))
      (fun z => P z.1 ∧ Q z.1 z.2) := by
  constructor
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro x hx
      exact nodup_mapSpl (h x hx).1 _ (fun _ _ t => congrArg Prod.snd t)
    · refine List.Pairwise.imp ?_ e.1
      intro x y d a ha b hb t
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hb
      exact d (congrArg Prod.fst t)
  · rintro ⟨x,y⟩
    constructor
    · intro u
      obtain ⟨v,a,b⟩ := List.mem_flatMap.mp u
      obtain ⟨w,hx,t⟩ := List.mem_map.mp b
      cases t
      exact ⟨(e.2 x).mp a,((h x a).2 y).mp hx⟩
    · rintro ⟨a,b⟩
      have m := (e.2 x).mpr a
      exact List.mem_flatMap.mpr ⟨x,m,List.mem_map.mpr ⟨y,((h x m).2 y).mpr b,rfl⟩⟩
open scoped Classical in
theorem marked_halfSpl (A : Fin r → Nat) (s : Nat) (hs : s<n) (anchor : Fin r)
    (l : List (markedSpl r n))
    (e : enumeratesSpl l (fun z => admissibleSpl A s anchor z.1 ∧ contactSpl z.1 z.2)) :
    l.length=2*(l.filter (fun z => decide (externalSpl z.1 z.2))).length := by
  apply half_involSpl l e.1 toggleSpl
  intro z m
  obtain ⟨v,c⟩ := (e.2 z).mp m
  obtain ⟨a,b,d,t⟩ := marked_switchSpl A s hs anchor z v c
  exact ⟨(e.2 _).mpr ⟨a,b⟩,d,by simp [t]⟩
open scoped Classical in
theorem double_countSpl (A : Fin r → Nat) (s : Nat) (hs : s<n) (anchor : Fin r)
    (ms : List (matchingSpl r n)) (cs : matchingSpl r n → List (Fin r × Fin r))
    (e : enumeratesSpl ms (admissibleSpl A s anchor))
    (h : ∀ m ∈ ms, enumeratesSpl (cs m) (contactSpl m)) :
    sigma ms (fun m => (cs m).length) =
      2*sigma ms (fun m => ((cs m).filter (fun t => decide (externalSpl m t))).length) := by
  have t := marked_halfSpl A s hs anchor _ (marked_listSpl ms _ cs contactSpl e h)
  simpa only [List.filter_flatMap,List.length_flatMap,List.filter_map,List.length_map,
    Function.comp_def,sigma] using t
open scoped Classical in
theorem anchored_halfSpl (A : Fin r → Nat) (s : Nat) (hs : s<n) (anchor : Fin r) :
    ∃ ms : List (matchingSpl r n), ∃ cs : matchingSpl r n → List (Fin r × Fin r),
    enumeratesSpl ms (admissibleSpl A s anchor) ∧ (∀ m, enumeratesSpl (cs m) (contactSpl m)) ∧
    sigma ms (fun m => (cs m).length) =
      2*sigma ms (fun m => ((cs m).filter (fun t => decide (externalSpl m t))).length) := by
  obtain ⟨ms,h⟩ := matches_listSpl (n:=n) A s anchor
  let cs := fun m : matchingSpl r n => Classical.choose (contacts_listSpl m)
  have e (m) : enumeratesSpl (cs m) (contactSpl m) := Classical.choose_spec (contacts_listSpl m)
  exact ⟨ms,cs,h,e,double_countSpl A s hs anchor ms cs h (fun m _ => e m)⟩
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
    sigma l A % n=sigma l g := by
  have sum (v : List α) (a : α → Nat) :
      Fin.ofNat n (sigma v (fun z => (x z+Fin.ofNat n (a z)).val)) =
        Fin.ofNat n (sigma v (fun z => (x z).val))+Fin.ofNat n (sigma v a) := by
    have step (i j : Nat) : Fin.ofNat n (i+j) = Fin.ofNat n i + Fin.ofNat n j :=
      Fin.ext (Nat.add_mod _ _ _)
    have val (u : Fin n) : Fin.ofNat n u.val = u := Fin.ext (Nat.mod_eq_of_lt u.isLt)
    induction v with
    | nil => simp [sigma]
    | cons i v ih =>
      simp only [sigma,List.map_cons,List.sum_cons] at *
      rw [step,val,ih,step,val,step]
      rw [assoc,← assoc (Fin.ofNat n (a i)),comm (Fin.ofNat n (a i)),assoc,assoc]
  have t := sum l A
  simp only [eq] at t
  have e := (perm.map (fun z => (x z+Fin.ofNat n (g z)).val)).sum_nat
  rw [List.map_map] at e
  simp only [Function.comp_def] at e
  unfold sigma at t
  rw [e] at t
  have d := t.symm.trans (sum l g)
  rw [comm,comm _ (Fin.ofNat n (sigma l g))] at d
  have k : Fin.ofNat n (sigma l A)=Fin.ofNat n (sigma l g) :=
    ((move _ _ _).mp d).trans (cancel _ _)
  exact (congrArg Fin.val k).trans (Nat.mod_eq_of_lt lt)
theorem orbit_feasibleSpl (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (x : Fin r → Fin n) (p : Fin r → Fin r) (g : Fin r → Nat) (anchor : Fin r)
    (m : admissibleSpl A s anchor (x,p,g)) (i j : Fin r) (d : ¬orbitSpl p i j) :
    feasibleSpl n A s (orbitSpl p i) := by
  classical
  obtain ⟨_,perm,sum,eq⟩ := m
  let U := List.finRange r
  let P := orbitSpl p i
  have a (z) : P (p z) ↔ P z :=
    ⟨invariantSpl U p perm P (fun _ h => orbit_transSpl h (orbit_nextSpl _ _))
      z (List.mem_finRange _),fun h => orbit_transSpl h (orbit_nextSpl _ _)⟩
  have b (f : Fin r → Bool) (h : ∀ z, f (p z)=f z) :
      ((U.filter f).map p).Perm (U.filter f) := by
    have t := perm.filter f
    rw [List.filter_map,show f ∘ p=f from funext h] at t
    exact t
  let f := fun z => decide (P z)
  let u := fun z => decide (¬P z)
  have c (l : List (Fin r)) : sigma (l.filter f) g + sigma (l.filter u) g = sigma l g := by
    induction l with
    | nil => rfl
    | cons z l ih =>
      by_cases v : P z <;> simp [sigma,f,u,v] at * <;> omega
  have e := (c U).trans sum
  refine ⟨⟨i,orbit_reflSpl _ _⟩,⟨j,d⟩,?_⟩
  have left := residue_blockSpl _ p (b f (by simp [f,a])) x A g (by omega) eq
  have right := residue_blockSpl _ p (b u (by simp [u,a])) x A g (by omega) eq
  exact (congrArg (fun z => z+_) left).trans ((congrArg (fun z => _+z) right).trans e)
theorem stable_orbitSpl {p : Fin r → Fin r} (perm : ((List.finRange r).map p).Perm (List.finRange r))
    (i z : Fin r) : orbitSpl p i z ↔ orbitSpl p i (p z) :=
  ⟨fun t => orbit_transSpl t (orbit_nextSpl _ _),invariantSpl _ p perm (orbitSpl p i)
    (fun _ h => orbit_transSpl h (orbit_nextSpl _ _)) z (List.mem_finRange _)⟩
theorem cut_of_contactSpl (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (x : Fin r → Fin n) (p : Fin r → Fin r) (g : Fin r → Nat) (anchor : Fin r)
    (m : admissibleSpl A s anchor (x,p,g)) (i j : Fin r) (ne : i≠j)
    (meet : meetsPool (x i,g i) (x j,g j)) (same : orbitSpl p i j) :
    ∃ P, feasibleSpl n A s P ∧ ∀ z, (¬(P z ↔ P (p z))) ↔ p z=i ∨ p z=j := by
  obtain ⟨a,b,c,d⟩ := m
  obtain ⟨e,f,w,_,_,t⟩ := switch_matchSpl List.mem_finRange (List.nodup_finRange r)
    A x g p s hs b c d ne meet
  let q := spliceSpl p i j
  have u : ¬orbitSpl q i j := fun h => (t.mp h) same
  have v : admissibleSpl A s anchor (x,q,switchedSpl x g i j) := ⟨a,e,f,w⟩
  refine ⟨orbitSpl q i,orbit_feasibleSpl A s hs _ _ _ _ v i j u,?_⟩
  intro z
  have o := stable_orbitSpl e i z
  have h := orbit_reflSpl q i
  change orbitSpl q i z ↔ orbitSpl q i (q z) at o
  by_cases l : p z=i
  · rw [show q z=j by simp [q,spliceSpl,swapSpl,l]] at o
    simp only [l,o,h,u,iff_true,not_false_eq_true,true_or]
  by_cases k : p z=j
  · rw [show q z=i by simp [q,spliceSpl,swapSpl,k,Ne.symm ne]] at o
    simp [k,o,h,u]
  rw [show q z=p z by simp [q,spliceSpl,swapSpl,l,k]] at o
  simp [o,l,k]
theorem one_contactSpl (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (x : Fin r → Fin n) (p : Fin r → Fin r) (g : Fin r → Nat) (anchor : Fin r)
    (m : admissibleSpl A s anchor (x,p,g)) (unique : atMostOneSpl n A s)
    (i j : Fin r) (ne : i≠j) (meet : meetsPool (x i,g i) (x j,g j))
    (same : orbitSpl p i j) :
    (∀ z w, orbitSpl p z w) ∧
    ∀ k l, k≠l → meetsPool (x k,g k) (x l,g l) → (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by
  obtain ⟨P,feas,cuts⟩ := cut_of_contactSpl A s hs x p g anchor m i j ne meet same
  have perm : ((List.finRange r).map p).Perm (List.finRange r) := m.2.1
  have all (z w) : orbitSpl p z w := by
    apply Classical.byContradiction
    intro h
    have f := orbit_feasibleSpl A s hs _ _ _ _ m z w h
    obtain ⟨a,_,e⟩ := List.mem_map.mp (perm.mem_iff.mpr (List.mem_finRange i))
    exact (cuts a).mpr (.inl e) ((unique _ _ feas f a (p a)).mpr (stable_orbitSpl perm z a))
  refine ⟨all,?_⟩
  intro k l d t
  obtain ⟨Q,v,b⟩ := cut_of_contactSpl A s hs x p g anchor m k l d t (all _ _)
  have aux (u) (h : u=i ∨ u=j) : u=k ∨ u=l := by
    obtain ⟨a,_,e⟩ := List.mem_map.mp (perm.mem_iff.mpr (List.mem_finRange u))
    subst u
    exact (b a).mp (fun w => (cuts a).mpr h ((unique _ _ feas v _ _).mpr w))
  have u := aux i (.inl rfl)
  have z := aux j (.inr rfl)
  grind
theorem meet_reverseSpl (v w : Fin n × Nat) (h : meetsPool v w) : meetsPool w v := by
  obtain ⟨a,b,p,q,t⟩ := h
  exact ⟨b,a,q,p,t.symm⟩
theorem rerouteSpl (x y : Fin n) (a b c d : Nat) (e : a+b=c+d)
    (t : x+Fin.ofNat n a=y+Fin.ofNat n d) (w : Fin n × Nat)
    (m : meetsPool (x,a) w) : meetsPool (x,c) w ∨ meetsPool (y,d) w := by
  obtain ⟨u,v,h,k,z⟩ := m
  change u≤a at h
  change x+Fin.ofNat n u=_ at z
  by_cases l : u≤c
  · exact .inl ⟨u,v,l,k,z⟩
  let j := d-(a-u)
  have q : x+Fin.ofNat n u+Fin.ofNat n (a-u)=y+Fin.ofNat n j+Fin.ofNat n (a-u) := by
    rw [← add_natD,← add_natD,show u+(a-u)=a by omega,
      show j+(a-u)=d by unfold j; omega,t]
  have r := ((move _ _ _).mp q).trans (cancel _ _)
  exact .inr ⟨j,v,show j≤d by unfold j; omega,k,r.symm.trans z⟩
theorem unique_pairSpl (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (x : Fin r → Fin n) (p : Fin r → Fin r) (g : Fin r → Nat) (anchor : Fin r)
    (m : admissibleSpl A s anchor (x,p,g)) (unique : atMostOneSpl n A s)
    (i j : Fin r) (ne : i≠j) (meet : meetsPool (x i,g i) (x j,g j))
    (k l : Fin r) (d : k≠l) (t : meetsPool (x k,g k) (x l,g l)) :
    (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by
  by_cases a : orbitSpl p i j
  · exact (one_contactSpl A s hs x p g anchor m unique i j ne meet a).2 k l d t
  obtain ⟨z,b,c,e⟩ := m
  have bound := (pair_sumSpl (List.nodup_finRange r)
    (List.mem_finRange i) (List.mem_finRange j) ne g).1
  change sigma (List.finRange r) g=s at c
  obtain ⟨f,_⟩ := switch_flipSpl x g ne (by omega) meet
  obtain ⟨bp,cp,ep,meet',_,toggle⟩ := switch_matchSpl List.mem_finRange (List.nodup_finRange r)
    A x g p s hs b c e ne meet
  let u := switchedSpl x g i j
  let q := spliceSpl p i j
  have v : admissibleSpl A s anchor (x,q,u) := ⟨z,bp,cp,ep⟩
  have h := (one_contactSpl A s hs x q u anchor v unique i j ne meet' (toggle.mpr a)).2
  have aux (w y : Fin r) (wy : w≠y) (hit : meetsPool (x w,g w) (x y,g y)) :
      y=i ∨ y=j := by
    by_cases yi : y=i
    · exact .inl yi
    by_cases yj : y=j
    · exact .inr yj
    rw [← show u y=g y by simp [u,switchedSpl,yi,yj]] at hit
    have bad (a : Fin r) (ay : a≠y) (hit : meetsPool (x a,u a) (x y,u y)) : False := by
      rcases h a y ay hit with ⟨_,l⟩|⟨l,_⟩
      · exact yj l.symm
      · exact yi l.symm
    by_cases wi : w=i
    · subst w
      exact False.elim ((rerouteSpl _ _ _ _ _ _ f.1 f.2.2.1.symm _ hit).elim
        (bad i (Ne.symm yi)) (bad j (Ne.symm yj)))
    by_cases wj : w=j
    · subst w
      have sum : g j+g i=u j+u i := by rw [Nat.add_comm,Nat.add_comm (u j)]; exact f.1
      exact False.elim ((rerouteSpl _ _ _ _ _ _ sum f.2.1.symm _ hit).elim
        (bad j (Ne.symm yj)) (bad i (Ne.symm yi)))
    rw [← show u w=g w by simp [u,switchedSpl,wi,wj]] at hit
    exact False.elim (bad _ wy hit)
  have e1 := aux k l d t
  have e2 := aux l k (Ne.symm d) (meet_reverseSpl _ _ t)
  grind
theorem few_marksSpl (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (anchor : Fin r) (m : matchingSpl r n) (v : admissibleSpl A s anchor m)
    (unique : atMostOneSpl n A s)
    (l : List (Fin r × Fin r)) (e : enumeratesSpl l (contactSpl m)) : l.length ≤ 1 := by
  obtain ⟨x,p,g⟩ := m
  match l with
  | [] => exact Nat.zero_le _
  | [_] => exact Nat.le_refl _
  | (i,j)::(k,w)::t =>
    obtain ⟨a,b⟩ := (e.2 (i,j)).mp List.mem_cons_self
    obtain ⟨c,f⟩ := (e.2 (k,w)).mp (List.mem_cons_of_mem _ List.mem_cons_self)
    change i<j at a
    change k<w at c
    rcases unique_pairSpl A s hs x p g anchor v unique i j (Fin.ne_of_lt a) b
      k w (Fin.ne_of_lt c) f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact False.elim ((List.nodup_cons.mp e.1).1 List.mem_cons_self)
    · omega
theorem no_split_contactSpl (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (anchor : Fin r) (m : matchingSpl r n) (v : admissibleSpl A s anchor m)
    (t : Fin r × Fin r) (h : contactSpl m t) :
    ∃ P, feasibleSpl n A s P := by
  obtain ⟨x,p,g⟩ := m
  obtain ⟨i,j⟩ := t
  obtain ⟨a,b⟩ := h
  by_cases d : orbitSpl p i j
  · obtain ⟨P,u,_⟩ := cut_of_contactSpl A s hs x p g anchor v i j (Fin.ne_of_lt a) b d
    exact ⟨P,u⟩
  exact ⟨_,orbit_feasibleSpl A s hs _ _ _ _ v i j d⟩
end Circle
namespace Circle
variable {n : Nat} [NeZero n]
def crsBridge (a : Times) (xs : Block) (w g : Walks n) (p q : Fin n) :=
  w.map Prod.snd = xs.map a ∧ w.map Prod.fst = g.map Prod.fst ∧
    p :: ends w = ends g ++ [q]
theorem crs_join (a : Times) (xs ys : Block) (w u g d : Walks n) (p q r : Fin n)
    (h : crsBridge a xs w g p q) (k : crsBridge a ys u d q r) :
    crsBridge a (xs ++ ys) (w ++ u) (g ++ d) p r := by
  refine ⟨by simp only [List.map_append,h.1,k.1],
    by simp only [List.map_append,h.2.1,k.2.1],?_⟩
  have app (l m : Walks n) : ends (l ++ m) = ends l ++ ends m := List.map_append
  rw [app,app,← List.cons_append,h.2.2,List.append_assoc,List.singleton_append,
    k.2.2,List.append_assoc]
theorem crs_block (a : Times) (xs : Block) (ne : xs ≠ []) (x : Fin n) (k : Nat) :
    ∃ w d : Walks n, crsBridge a xs w ((x,k)::d) (x+Fin.ofNat n k)
        (x+Fin.ofNat n (sigma xs a)) ∧ span d = 0 := by
  induction xs generalizing x k with
  | nil => contradiction
  | cons i xs ih =>
    let y := x+Fin.ofNat n (a i)
    have step : crsBridge a [i] [(x,a i)] [(x,k)] (x+Fin.ofNat n k) y :=
      ⟨rfl,rfl,rfl⟩
    by_cases e : xs = []
    · subst xs
      exact ⟨[(x,a i)],[],by simpa [sigma] using step,rfl⟩
    obtain ⟨w,d,h,q⟩ := ih e y 0
    rw [Fin.ofNat_zero,Fin.add_zero] at h
    refine ⟨(x,a i)::w,(y,0)::d,?_,by simpa [span] using q⟩
    rw [show sigma (i::xs) a = a i + sigma xs a by simp [sigma],add_natD]
    exact crs_join _ _ _ _ _ _ _ _ _ _ step h
def crsSum : List (Fin n) → Fin n
  | [] => 0
  | x::xs => x+crsSum xs
theorem crs_end_sum (w : Walks n) :
    crsSum (ends w) = crsSum (w.map Prod.fst) + Fin.ofNat n (span w) := by
  induction w with
  | nil => simp [ends,span,crsSum]
  | cons p w ih =>
    rw [show ends (p::w) = (p.1+Fin.ofNat n p.2)::ends w from rfl,
      crsSum,ih,List.map_cons,crsSum,
      show span (p::w)=p.2+span w by simp [span],add_natD]
    rw [assoc,← assoc (Fin.ofNat n p.2),comm (Fin.ofNat n p.2),assoc,assoc,assoc]
theorem crs_close (a : Times) (xs : Block) (w g : Walks n) (p q : Fin n)
    (h : crsBridge a xs w g p q) (m : sigma xs a = 2*n+span g) : p = q := by
  have app (l : List (Fin n)) : crsSum (l ++ [q]) = q + crsSum l := by
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.cons_append,crsSum,ih,← assoc,comm x q,assoc,crsSum]
  have u : Fin.ofNat n (span w) = Fin.ofNat n (span g) := by
    apply Fin.ext
    change span w%n=span g%n
    rw [span,h.1,← show sigma xs a=(xs.map a).sum from rfl,m,Nat.add_comm,Nat.add_mul_mod_self_right]
  have v := congrArg crsSum h.2.2
  rw [crsSum,app,crs_end_sum,crs_end_sum,h.2.1,u] at v
  exact ((move _ _ _).mp v).trans (cancel _ _)
theorem crs_contact_pair (p q : Fin n × Nat) (w : Walks n)
    (s : span (p::w) < n) (i : q ∈ w) (m : meetsPool p q) :
    1 + totalMeet w ≤ totalMeet (p::w) := by
  have u : q.2 ≤ span w := unit_le_mass _ _ (List.mem_map.mpr ⟨_,i,rfl⟩)
  rw [show span (p::w)=p.2+span w by simp [span]] at s
  have v := List.length_pos_of_mem ((pair_in_list p q w (by omega)).mpr ⟨i,m⟩)
  rw [totalMeet]
  omega
theorem crs_contact_tail (l w : Walks n) : totalMeet w ≤ totalMeet (l ++ w) := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons p l ih => rw [List.cons_append,totalMeet]; omega
theorem crs_contact_two (p q u v : Fin n × Nat) (l w : Walks n)
    (s : span (p::(l ++ q::w)) < n) (i : u ∈ q::w) (j : v ∈ w)
    (m : meetsPool p u) (k : meetsPool q v) :
    2 ≤ totalMeet (p::(l ++ q::w)) := by
  have b : span (q::w)<n := by
    simp only [span,List.map_cons,List.map_append,List.sum_cons,List.sum_append] at *
    omega
  have h := crs_contact_pair _ _ _ s (List.mem_append_right _ i) m
  have g := crs_contact_pair _ _ _ b j k
  have t := crs_contact_tail l (q::w)
  omega
def crsRaw (n s : Nat) [NeZero n] (a : Times) (xs : Block) :=
  ∃ (ys : Block) (w g : Walks n) (p : Fin n), ys.Perm xs ∧ crsBridge a ys w g p p ∧
    span g = s ∧ 2 ≤ totalMeet g
theorem crs_make (a : Times) (xs ys : Block) (s : Nat)
    (m : sigma xs a = 2*n+s) (ord : ys.Perm xs)
    (w g : Walks n) (p q : Fin n) (b : crsBridge a ys w g p q)
    (sl : span g = s) (me : 2 ≤ totalMeet g) : crsRaw n s a xs := by
  have e := crs_close _ _ _ _ _ _ b (by rw [sl,← m]; exact time_weight _ _ _ ord)
  subst q
  exact ⟨ys,w,g,p,ord,b,sl,me⟩
theorem crs_residue (k : Nat) : Fin.ofNat n (k%n) = Fin.ofNat n k :=
  Fin.ext (Nat.mod_mod _ _)
theorem crs_disjoint (a : Times) (xs A B C : Block) (s : Nat) (hs : s<n)
    (m : sigma xs a = 2*n+s) (ord : (A ++ B ++ C).Perm xs)
    (eA : A≠[]) (eB : B≠[]) (eC : C≠[])
    (hA : sigma A a%n ≤ s) (hB : sigma B a%n ≤ s) : crsRaw n s a xs := by
  let x := Fin.ofNat n (s-sigma A a%n)
  let y : Fin n := 0
  let z := y + Fin.ofNat n (sigma B a)
  obtain ⟨w,d,h,u⟩ := crs_block a A eA x 0
  obtain ⟨v,f,i,t⟩ := crs_block a B eB y s
  obtain ⟨r,j,k,o⟩ := crs_block a C eC z 0
  have ex : x + Fin.ofNat n (sigma A a) = y + Fin.ofNat n s := by
    unfold x y
    rw [← crs_residue (sigma A a),Fin.zero_add]
    exact (Fin.ext (Nat.add_mod _ _ n)).symm.trans
      (congrArg (Fin.ofNat n) (Nat.sub_add_cancel hA))
  rw [ex] at h
  rw [Fin.ofNat_zero,Fin.add_zero] at k
  have b := crs_join _ _ _ _ _ _ _ _ _ _ (crs_join _ _ _ _ _ _ _ _ _ _ h i) k
  have sl : span (((x,0)::d ++ (y,s)::f) ++ (z,0)::j) = s := by
    simp only [span,List.map_cons,List.map_append,List.sum_cons,List.sum_append] at *
    omega
  apply crs_make _ _ _ _ m ord _ _ _ _ b sl
  simp only [List.append_assoc,List.cons_append] at sl ⊢
  apply crs_contact_two (u := (y,s)) (v := (z,0)) _ _ _ _
    (by rw [sl]; exact hs) List.mem_cons_self (by simp)
  · exact ⟨0,s-sigma A a%n,Nat.le_refl _,Nat.sub_le _ _,by simp [x,y]⟩
  · exact ⟨sigma B a%n,0,hB,Nat.le_refl _,by simp [z,crs_residue]⟩
theorem crs_shift_pair (i j t z : Nat) (e : t=(i+j)%n) (h : z≤t) :
    (Fin.ofNat n i + inv (Fin.ofNat n z)) + Fin.ofNat n j = 0 + Fin.ofNat n (t-z) := by
  have e' : Fin.ofNat n i + Fin.ofNat n j = Fin.ofNat n t := by
    rw [e,crs_residue]
    exact (Fin.ext (Nat.add_mod _ _ n)).symm
  rw [assoc,comm (inv _),← assoc,e',Fin.zero_add]
  have r : Fin.ofNat n (t-z) + Fin.ofNat n z = Fin.ofNat n t :=
    (Fin.ext (Nat.add_mod _ _ n)).symm.trans (congrArg (Fin.ofNat n) (Nat.sub_add_cancel h))
  exact ((move _ _ _).mp r).symm
theorem crs_crossing (a : Times) (xs I J U V : Block) (s : Nat) (hs : s<n)
    (m : sigma xs a = 2*n+s) (ord : (V ++ I ++ J ++ U).Perm xs)
    (eI : I≠[]) (eJ : J≠[]) (eU : U≠[]) (eV : V≠[])
    (hA : (sigma I a + sigma J a)%n ≤ s)
    (hB : (sigma I a + sigma V a)%n ≤ s) : crsRaw n s a xs := by
  let t := (sigma I a + sigma J a)%n
  let u := (sigma I a + sigma V a)%n
  let z := min t u
  let l := s+z-t-u
  let x := Fin.ofNat n (sigma I a) + inv (Fin.ofNat n z)
  let y : Fin n := 0
  obtain ⟨w,d,h,o⟩ := crs_block a V eV x l
  obtain ⟨v,f,i,g⟩ := crs_block a I eI y (u-z)
  obtain ⟨r,j,k,p⟩ := crs_block a J eJ x z
  obtain ⟨c,b,q,m'⟩ := crs_block a U eU y (t-z)
  have e : x + Fin.ofNat n z = y + Fin.ofNat n (sigma I a) := by simp [x,y]
  rw [show x+Fin.ofNat n (sigma V a)=y+Fin.ofNat n (u-z) from
    crs_shift_pair _ _ u z rfl (Nat.min_le_right _ _)] at h
  rw [← e] at i
  rw [show x+Fin.ofNat n (sigma J a)=y+Fin.ofNat n (t-z) from
    crs_shift_pair _ _ t z rfl (Nat.min_le_left _ _)] at k
  have ch := crs_join _ _ _ _ _ _ _ _ _ _
    (crs_join _ _ _ _ _ _ _ _ _ _ (crs_join _ _ _ _ _ _ _ _ _ _ h i) k) q
  have sl : span ((((x,l)::d ++ (y,u-z)::f) ++ (x,z)::j) ++ (y,t-z)::b) = s := by
    have budget : l + (u-z) + z + (t-z) = s := by
      unfold l z t u
      omega
    simp only [span,List.map_cons,List.map_append,List.sum_cons,List.sum_append] at o g p m' ⊢
    omega
  apply crs_make _ _ _ _ m ord _ _ _ _ ch sl
  simp only [List.append_assoc,List.cons_append] at sl ⊢
  apply crs_contact_two (u := (x,z)) (v := (y,t-z)) _ _ _ _
    (by rw [sl]; exact hs) (by simp) (by simp)
  · exact ⟨0,0,Nat.zero_le _,Nat.zero_le _,rfl⟩
  · exact ⟨0,0,Nat.zero_le _,Nat.zero_le _,rfl⟩
def crsSplits (n s : Nat) (a : Times) (i : Nat) (xs : Block) :=
  (cuts xs).filter fun p =>
    !p.2.isEmpty && (sigma (i::p.1) a%n + sigma p.2 a%n == s)
theorem crs_cut_pred (xs : Block) (nd : xs.Nodup) (p : Block × Block) :
    p ∈ cuts xs ↔ ∃ P : Nat → Bool,
      p = (xs.filter P,xs.filter fun j => !P j) := by
  induction xs generalizing p with
  | nil =>
    constructor
    · intro h
      exact ⟨fun _ => false,by simpa [cuts] using h⟩
    · rintro ⟨P,rfl⟩
      simp [cuts]
  | cons i xs ih =>
    obtain ⟨e,u⟩ := List.nodup_cons.mp nd
    have step (P : Nat → Bool) (b : Bool) :
        ∃ Q : Nat → Bool, Q i = b ∧ xs.filter Q = xs.filter P ∧
          (xs.filter fun j => !Q j) = (xs.filter fun j => !P j) := by
      let Q (j : Nat) := if j = i then b else P j
      have r (j : Nat) (h : j ∈ xs) : Q j = P j :=
        by simp [Q,show j≠i from fun a => e (a ▸ h)]
      exact ⟨Q,by simp [Q],List.filter_congr r,List.filter_congr
        (fun j h => congrArg (!·) (r j h))⟩
    simp only [cuts,List.mem_append,List.mem_map]
    constructor
    · rintro (⟨p,h,rfl⟩|⟨p,h,rfl⟩)
      · obtain ⟨P,rfl⟩ := (ih u p).mp h
        obtain ⟨Q,b,c,d⟩ := step P true
        exact ⟨Q,by simp [b,c,d]⟩
      · obtain ⟨P,rfl⟩ := (ih u p).mp h
        obtain ⟨Q,b,c,d⟩ := step P false
        exact ⟨Q,by simp [b,c,d]⟩
    · rintro ⟨P,rfl⟩
      have h := (ih u _).mpr ⟨P,rfl⟩
      cases e : P i with
      | false => exact Or.inr ⟨_,h,by simp [e]⟩
      | true => exact Or.inl ⟨_,h,by simp [e]⟩
theorem crs_cuts_unique (xs : Block) (nd : xs.Nodup) : (cuts xs).Nodup := by
  induction xs with
  | nil => simp [cuts]
  | cons i xs ih =>
    obtain ⟨e,u⟩ := List.nodup_cons.mp nd
    rw [cuts,List.nodup_append]
    refine ⟨(ih u).map _ (by intro x y h k; apply h; cases x; cases y; simpa using k),
      (ih u).map _ (by intro x y h k; apply h; cases x; cases y; simpa using k),?_⟩
    intro x hx y hy k
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨w,r,rfl⟩ := List.mem_map.mp hy
    obtain ⟨P,rfl⟩ := (crs_cut_pred xs u w).mp r
    have m : i ∈ xs.filter P := by rw [← show i::z.1 = xs.filter P from (Prod.mk.inj k).1]; exact List.mem_cons_self
    exact e (List.mem_filter.mp m).1
theorem crs_split_spec (n s : Nat) (a : Times) (i : Nat) (xs : Block)
    (nd : xs.Nodup) (p : Block × Block) :
    p ∈ crsSplits n s a i xs ↔
      (∃ P : Nat → Bool, p=(xs.filter P,xs.filter fun j => !P j)) ∧
      p.2≠[] ∧ sigma (i::p.1) a%n + sigma p.2 a%n = s := by
  simp [crsSplits,crs_cut_pred xs nd]
theorem crs_split_unique (n s : Nat) (a : Times) (i : Nat) (xs : Block)
    (nd : xs.Nodup) : (crsSplits n s a i xs).Nodup :=
  (crs_cuts_unique _ nd).filter _
theorem crs_cases (a : Times) (xs I J U V : Block) (s : Nat) (hs : s<n)
    (m : sigma xs a = 2*n+s) (ord : ((I ++ J) ++ (V ++ U)).Perm xs)
    (eI : I≠[]) (eA : V ++ U≠[]) (eB : J ++ U≠[]) (diff : J≠[] ∨ V≠[])
    (hA : (sigma I a + sigma J a)%n + (sigma V a + sigma U a)%n = s)
    (hB : (sigma I a + sigma V a)%n + (sigma J a + sigma U a)%n = s) :
    crsRaw n s a xs := by
  by_cases j : J=[]
  · subst J
    have v : V≠[] := diff.resolve_left (fun h => h rfl)
    simp only [List.append_nil,List.nil_append] at ord eB
    simp only [show sigma [] a=0 from rfl,Nat.zero_add,Nat.add_zero] at hA hB
    apply crs_disjoint _ _ I U V _ hs m _ eI eB v (by omega) (by omega)
    rw [List.append_assoc]
    exact (List.perm_append_comm.append_left I).trans ord
  by_cases v : V=[]
  · subst V
    simp only [List.nil_append] at ord eA
    simp only [show sigma [] a=0 from rfl,Nat.zero_add,Nat.add_zero] at hA hB
    apply crs_disjoint _ _ I U J _ hs m _ eI eA j (by omega) (by omega)
    rw [List.append_assoc] at ord ⊢
    exact (List.perm_append_comm.append_left I).trans ord
  by_cases u : U=[]
  · subst U
    rw [List.append_nil] at ord
    simp only [show sigma [] a=0 from rfl,Nat.add_zero] at hA hB
    apply crs_disjoint _ _ V J I _ hs m _ v j eI (by omega) (by omega)
    exact List.perm_append_comm.trans ((List.perm_append_comm.append_left I).trans
      (by rwa [← List.append_assoc]))
  apply crs_crossing _ _ I J U V _ hs m _ eI j u v (by omega) (by omega)
  rw [← List.append_assoc] at ord
  rw [List.append_assoc V I J]
  exact (List.perm_append_comm.append_right U).trans ord
theorem crs_raw_splits (a : Times) (i : Nat) (xs : Block) (s : Nat) (hs : s<n)
    (nd : xs.Nodup) (m : sigma (i::xs) a = 2*n+s)
    (many : 2 ≤ (crsSplits n s a i xs).length) : crsRaw n s a (i::xs) := by
  have two : ∃ p ∈ crsSplits n s a i xs, ∃ q ∈ crsSplits n s a i xs, p ≠ q := by
    have d := crs_split_unique n s a i xs nd
    generalize crsSplits n s a i xs = l at *
    match l with
    | [] | [_] => simp at many
    | p::q::l =>
      exact ⟨p,by simp,q,by simp,fun e => (List.nodup_cons.mp d).1 (by simp [e])⟩
  obtain ⟨p,hp,q,hq,e⟩ := two
  obtain ⟨⟨P,rfl⟩,neP,tP⟩ := (crs_split_spec _ _ _ _ _ nd _).mp hp
  obtain ⟨⟨Q,rfl⟩,neQ,tQ⟩ := (crs_split_spec _ _ _ _ _ nd _).mp hq
  let A := xs.filter P
  let D := xs.filter fun j => !P j
  let I := i::A.filter Q
  let J := A.filter fun j => !Q j
  let U := D.filter fun j => !Q j
  let V := D.filter Q
  have w : (A ++ D).Perm xs := List.filter_append_perm P xs
  have b : (I ++ J).Perm (i::A) := (List.filter_append_perm Q A).cons i
  have c : (V ++ U).Perm D := List.filter_append_perm Q D
  have d : (I ++ V).Perm (i::xs.filter Q) := by
    have := w.filter Q
    rw [List.filter_append] at this
    exact this.cons _
  have f : (J ++ U).Perm (xs.filter fun j => !Q j) := by
    have := w.filter fun j => !Q j
    rwa [List.filter_append] at this
  have pair (u v y : Block) (h : (u ++ v).Perm y) :
      sigma u a + sigma v a = sigma y a := by
    simpa only [sigma,List.map_append,List.sum_append] using time_weight a _ _ h
  apply crs_cases _ _ I J U V _ hs m ((b.append c).trans (w.cons _)) (by simp [I])
  · intro z
    exact neP (List.eq_nil_of_length_eq_zero (by rw [← c.length_eq,z]; rfl))
  · intro z
    exact neQ (List.eq_nil_of_length_eq_zero (by rw [← f.length_eq,z]; rfl))
  · by_cases j : J=[]
    · right
      intro v
      have eq (l : Nat) (h : l ∈ xs) : P l = Q l := by
        cases p : P l <;> cases q : Q l
        · rfl
        · exact False.elim ((List.filter_eq_nil_iff.mp v) l
            (by simp [D,h,p]) q)
        · exact False.elim ((List.filter_eq_nil_iff.mp j) l
            (by simp [A,h,p]) (by simp [q]))
        · rfl
      exact e (Prod.ext (List.filter_congr eq) (List.filter_congr
        (fun l h => congrArg (!·) (eq l h))))
    · exact Or.inl j
  · rw [pair _ _ _ b,pair _ _ _ c]
    exact tP
  · rw [pair _ _ _ d,pair _ _ _ f]
    exact tQ
theorem crs_offset_symm (p q : Fin n × Nat) (h : p.2+q.2<n) :
    offsetYes p.1 q.1 p.2 q.2 = offsetYes q.1 p.1 q.2 p.2 := by
  have e : meetsPool p q ↔ meetsPool q p := by
    constructor <;> rintro ⟨i,j,u,v,t⟩ <;> exact ⟨j,i,v,u,t.symm⟩
  have r := ((offset_iff p.1 q.1 p.2 q.2 h).symm.trans e).trans
    (offset_iff q.1 p.1 q.2 p.2 (by omega))
  simp only [offsetYes,r]
theorem crs_meet_perm (w v : Walks n) (h : w.Perm v) (s : span w<n) :
    totalMeet w = totalMeet v := by
  induction h with
  | nil => rfl
  | @cons p w v h ih =>
    have r := (h.filter (fun q => offsetYes p.1 q.1 p.2 q.2 == 1)).length_eq
    have t : span w<n := by simp [span] at s ⊢; omega
    rw [totalMeet,totalMeet,ih t,meetList,meetList,r]
  | swap p q l =>
    have t : p.2+q.2<n := by simp [span] at s; omega
    simp only [totalMeet,meetList,List.filter_cons,crs_offset_symm p q t]
    split <;> try simp only [List.length_cons]
    all_goals omega
  | trans h k ih j =>
    rw [ih s,j (by rwa [← span_permD _ _ h])]
def crsMove (t : Fin n) (p : Fin n × Nat) := (t+p.1,p.2)
theorem crs_offset_move (t : Fin n) (p q : Fin n × Nat) (h : p.2+q.2<n) :
    offsetYes (crsMove t p).1 (crsMove t q).1 (crsMove t p).2 (crsMove t q).2 =
    offsetYes p.1 q.1 p.2 q.2 := by
  have e : meetsPool (crsMove t p) (crsMove t q) ↔ meetsPool p q := by
    constructor
    · rintro ⟨i,j,u,v,b⟩
      refine ⟨i,j,u,v,?_⟩
      simp only [crsMove,assoc] at b
      have := congrArg (fun l => l+inv t) b
      simpa only [comm t (p.1+_),comm t (q.1+_),cancel] using this
    · rintro ⟨i,j,u,v,b⟩
      exact ⟨i,j,u,v,by simp only [crsMove,assoc,b]⟩
  have r := ((offset_iff (crsMove t p).1 (crsMove t q).1 (crsMove t p).2
    (crsMove t q).2 h).symm.trans e).trans (offset_iff _ _ _ _ h)
  simp only [offsetYes,r]
theorem crs_meet_move (t : Fin n) (w : Walks n) (s : span w < n) :
    totalMeet (w.map (crsMove t)) = totalMeet w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rw [show span (p::w)=p.2+span w by simp [span]] at s
    have r (q) (i : q ∈ w) : p.2+q.2<n := by
      have a : q.2 ≤ span w := unit_le_mass _ _ (List.mem_map.mpr ⟨_,i,rfl⟩)
      omega
    rw [List.map_cons,totalMeet,totalMeet,ih (by omega),meetList,meetList,
      List.filter_map,List.length_map]
    have e := List.filter_congr (l := w)
      (p := fun q => offsetYes (crsMove t p).1 (crsMove t q).1
        (crsMove t p).2 (crsMove t q).2 == 1)
      (q := fun q => offsetYes p.1 q.1 p.2 q.2 == 1)
      (fun q i => by rw [crs_offset_move t _ _ (r q i)])
    simp only [Function.comp_def,e]
def crsWalk (x : Nat → Fin n) (a : Times) (xs : Block) : Walks n :=
  xs.map fun i => (x i,a i)
def crsEnds (x : Nat → Fin n) (a : Times) (i : Nat) := x i + Fin.ofNat n (a i)
theorem crs_walk_ends (x : Nat → Fin n) (a : Times) (xs : Block) :
    ends (crsWalk x a xs) = xs.map (crsEnds x a) := by
  simp [ends,crsWalk,crsEnds,Function.comp_def]
omit [NeZero n] in
theorem crs_walk_span (x : Nat → Fin n) (a : Times) (xs : Block) :
    span (crsWalk x a xs) = sigma xs a := by
  simp [span,crsWalk,sigma,Function.comp_def]
theorem crs_assign {α : Type} (d : α) (xs : Block) (v : List α)
    (nd : xs.Nodup) (len : v.length=xs.length) :
    ∃ f : Nat → α, xs.map f=v := by
  induction xs generalizing v with
  | nil => exact ⟨fun _ => d, (List.eq_nil_of_length_eq_zero len).symm⟩
  | cons i xs ih =>
    obtain ⟨e,r⟩ := List.nodup_cons.mp nd
    cases v with
    | nil => contradiction
    | cons u v =>
      obtain ⟨f,h⟩ := ih v r (Nat.succ.inj len)
      let b (j : Nat) := if j=i then u else f j
      have t : xs.map b = xs.map f :=
        List.map_congr_left (fun j h => by simp [b,show j≠i from fun a => e (a ▸ h)])
      exact ⟨b,by rw [List.map_cons,t,h]; simp [b]⟩
omit [NeZero n] in
theorem crs_walk_eq (x : Nat → Fin n) (a : Times) (xs : Block) (w : Walks n)
    (l : w.map Prod.fst=xs.map x) (r : w.map Prod.snd=xs.map a) :
    w=crsWalk x a xs := by
  induction xs generalizing w with
  | nil => cases w <;> first | rfl | contradiction
  | cons i xs ih =>
    cases w with
    | nil => contradiction
    | cons p w =>
      simp only [List.map_cons,List.cons.injEq] at l r
      change p::w = (x i,a i)::crsWalk x a xs
      rw [ih w l.2 r.2,show p=(x i,a i) from Prod.ext l.1 r.1]
def crsCycle (xs : Block) (s : Nat) (a : Times) (x : Nat → Fin n) (g π : Times) :=
  (xs.map π).Perm xs ∧
    (∃ (j : Nat) (ys : Block), (j::ys).Perm xs ∧ (j::ys).map π = ys ++ [j]) ∧
    (∀ i ∈ xs, crsEnds x a i = crsEnds x g (π i)) ∧ sigma xs g = s
theorem crs_read (a : Times) (i : Nat) (xs : Block) (s : Nat) (hs : s<n)
    (nd : (i::xs).Nodup) (raw : crsRaw n s a (i::xs)) :
    ∃ (x : Nat → Fin n) (g π : Times), crsCycle (i::xs) s a x g π ∧
      2 ≤ totalMeet (crsWalk x g (i::xs)) := by
  obtain ⟨ys,w,u,p,ord,⟨lw,st,en⟩,m,me⟩ := raw
  have dl := ord.symm.nodup nd
  have sz : w.length=ys.length := by simpa using congrArg List.length lw
  have tz : u.length=ys.length := by
    have e := congrArg List.length st
    simp only [List.length_map] at e
    omega
  obtain ⟨x,hx⟩ := crs_assign 0 ys (w.map Prod.fst) dl (by simpa using sz)
  obtain ⟨g,hg⟩ := crs_assign 0 ys (u.map Prod.snd) dl (by simpa using tz)
  have ew := crs_walk_eq x a ys w hx.symm lw
  have eu := crs_walk_eq x g ys u (hx.trans st).symm hg.symm
  subst w u
  rw [crs_walk_span] at m
  have sl : sigma (i::xs) g=s := (time_weight g _ _ ord).symm.trans m
  have h : 2 ≤ totalMeet (crsWalk x g (i::xs)) := by
    rw [← crs_meet_perm (crsWalk x g ys) (crsWalk x g (i::xs)) (ord.map (fun j => (x j,g j))) (by
      change span (crsWalk x g ys)<n
      rwa [crs_walk_span,m])]
    exact me
  cases ys with
  | nil => have := ord.length_eq; contradiction
  | cons j ys =>
    obtain ⟨π,e⟩ := crs_assign 0 (j::ys) (ys ++ [j]) dl (by simp)
    have pp : ((i::xs).map π).Perm (i::xs) :=
      (ord.symm.map π).trans ((List.Perm.of_eq e).trans ((List.perm_append_singleton _ _).trans ord))
    refine ⟨x,g,π,⟨pp,⟨j,ys,ord,e⟩,?_,sl⟩,h⟩
    rw [crs_walk_ends,crs_walk_ends,show (j::ys).map (crsEnds x g) =
      crsEnds x g j :: ys.map (crsEnds x g) from rfl,List.cons_append,List.cons.injEq] at en
    obtain ⟨rfl,en⟩ := en
    have ee : (j::ys).map (crsEnds x a) = (j::ys).map (crsEnds x g ∘ π) := by
      rw [← List.map_map,e,List.map_append,en]; rfl
    exact fun k hk => List.map_inj_left.mp ee k (ord.mem_iff.mpr hk)
theorem crs_anchor (a : Times) (xs : Block) (s : Nat) (hs : s<n)
    (x : Nat → Fin n) (g π : Times) (r : crsCycle xs s a x g π)
    (h : 2 ≤ totalMeet (crsWalk x g xs)) (i : Nat) :
    ∃ y : Nat → Fin n, y i=0 ∧ crsCycle xs s a y g π ∧
      2 ≤ totalMeet (crsWalk y g xs) := by
  let t := inv (x i)
  let y (j) := t+x j
  refine ⟨y,by simp [y,t,comm (inv _)],
    ⟨r.1,r.2.1,?_,r.2.2.2⟩,?_⟩
  · intro k hk
    have e := r.2.2.1 k hk
    simp only [crsEnds,y,assoc] at e ⊢
    rw [e]
  · have e : crsWalk y g xs=(crsWalk x g xs).map (crsMove t) := by
      simp [crsWalk,y,crsMove,Function.comp_def]
    rw [e,crs_meet_move _ _ (by rwa [crs_walk_span,r.2.2.2])]
    exact h
theorem crs_ordered_ends (a : Times) (xs ys : Block) (s : Nat)
    (x : Nat → Fin n) (g π : Times) (c : crsCycle xs s a x g π) (o : ys.Perm xs) :
    ends (crsWalk x g (ys.map π)) = ends (crsWalk x a ys) := by
  rw [crs_walk_ends,crs_walk_ends,List.map_map]
  exact List.map_congr_left (fun j h => (c.2.2.1 j (o.mem_iff.mp h)).symm)
theorem crs_cover (a : Times) (xs : Block) (s : Nat) (hs : s<n)
    (m : sigma xs a = 2*n+s) (x : Nat → Fin n) (g π : Times)
    (c : crsCycle xs s a x g π) : ∀ v, 2 ≤ visits (crsWalk x a xs) v := by
  apply (slack_matching _ s (by rwa [crs_walk_span]) hs).mpr
  refine ⟨crsWalk x g xs,by simp [crsWalk,Function.comp_def],?_,
    by rw [crs_walk_span,c.2.2.2]⟩
  rw [← crs_ordered_ends _ _ _ _ _ _ _ c (List.Perm.refl xs),crs_walk_ends,crs_walk_ends]
  exact c.1.symm.map _
def crsOrdered (a : Times) (x : Nat → Fin n) (r : Fin n) (ys : Block) :=
  ys.Pairwise fun i j =>
    let u := clk r (crsEnds x a i)
    let v := clk r (crsEnds x a j)
    u < v ∨ (u = v ∧ i ≤ j)
theorem crs_sort (a : Times) (xs : Block) (x : Nat → Fin n) (r : Fin n) :
    ∃ ys : Block, ys.Perm xs ∧ crsOrdered a x r ys := by
  let le (i j : Nat) := decide (clk r (crsEnds x a i) < clk r (crsEnds x a j) ∨
    (clk r (crsEnds x a i) = clk r (crsEnds x a j) ∧ i ≤ j))
  have tr (i j k : Nat) : le i j = true → le j k = true → le i k = true := by
    simp only [le,decide_eq_true_eq]
    omega
  have to (i j : Nat) : (le i j || le j i) = true := by
    simp only [Bool.or_eq_true,le,decide_eq_true_eq]
    omega
  refine ⟨xs.mergeSort le,List.mergeSort_perm xs le,?_⟩
  simpa only [crsOrdered,le,decide_eq_true_eq] using List.pairwise_mergeSort tr to xs
theorem crs_times (a : Times) (x : Nat → Fin n) (r : Fin n) (ys : Block)
    (o : crsOrdered a x r ys) : orderedD ((ends (crsWalk x a ys)).map (clk r)) := by
  rw [crs_walk_ends,List.map_map,orderedD,List.pairwise_map]
  exact o.imp (fun h => h.elim Nat.le_of_lt (fun e => Nat.le_of_eq e.1))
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
    crsStrict a xs ys x π r := by
  let w := crsWalk x g (ys.map π)
  have p := (o.map π).trans c.1
  have q : w.Perm (crsWalk x g xs) := p.map _
  have st : w.map Prod.fst=(ys.map π).map x := by simp [w,crsWalk,Function.comp_def]
  have en : ends w = ends (crsWalk x a ys) := crs_ordered_ends _ _ _ _ _ _ _ c o
  have u : span w<n := by rw [span_permD _ _ q,crs_walk_span,c.2.2.2]; exact hs
  have v (j) (b : j ∈ w) := cut j (q.mem_iff.mp b)
  have ord := crs_times _ _ _ _ sort
  rw [← en] at ord
  have ok := (walk_totalD _ _ _ _ (unwrap_record x r _ _ st v)).2
  have sz := p.length_eq.symm.trans ok.2
  have mem := (schedule_iff _ _ _ _ sz).mpr ⟨p,ok.1⟩
  have ci := contact_index r x _ w u st v ord
  rw [crs_meet_perm _ _ q u,schedule_contacts _ _ _ _ ord sz mem] at ci
  have z := count_all_contacts _ _ _ _ ord sz mem
  rw [schedule_contacts _ _ _ _ ord sz mem] at z
  unfold crsStrict
  rw [← en]
  exact ⟨mem,by omega,by omega⟩
theorem crs_two_splits (a : Times) (i : Nat) (xs : Block) (s : Nat) (hs : s<n)
    (nd : (i::xs).Nodup) (m : sigma (i::xs) a = 2*n+s)
    (many : 2 ≤ (crsSplits n s a i xs).length) :
    ∃ (x : Nat → Fin n) (g π : Times), x i=0 ∧ crsCycle (i::xs) s a x g π ∧
      (∀ v, 2 ≤ visits (crsWalk x a (i::xs)) v) ∧
      2 ≤ totalMeet (crsWalk x g (i::xs)) ∧
      ∃ (r : Fin n) (ys : Block), (∀ p ∈ crsWalk x g (i::xs), clk r p.1+p.2<n) ∧
        ys.Perm (i::xs) ∧ crsOrdered a x r ys ∧ crsStrict a (i::xs) ys x π r := by
  obtain ⟨x,g,π,c,h⟩ := crs_read a i xs s hs nd
    (crs_raw_splits _ _ _ _ hs (List.nodup_cons.mp nd).2 m many)
  obtain ⟨y,z,d,k⟩ := crs_anchor _ _ _ hs _ _ _ c h i
  obtain ⟨r,t⟩ := vacantD (crsWalk y g (i::xs)) (by rwa [crs_walk_span,d.2.2.2])
  obtain ⟨ys,p,o⟩ := crs_sort a (i::xs) y r
  have u := unwrap_list r _ t
  exact ⟨y,g,π,z,d,crs_cover _ _ _ hs m _ _ _ d,k,
    r,ys,u,p,o,crs_pool_strict _ _ _ _ hs _ _ _ d k r u p o⟩
theorem crs_cuts_empty (xs : Block) :
    (cuts xs).filter (fun p => p.2.isEmpty) = [(xs,[])] := by
  induction xs with
  | nil => rfl
  | cons j xs ih => simp [cuts,List.filter_map,Function.comp_def,ih]
theorem crs_flat_single {α β : Type} (l : List α) (p : α → Bool)
    (f : α → β) (g : α → List β) (h : ∀ i, g i = if p i then [f i] else []) :
    l.flatMap g = (l.filter p).map f := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,h,ih,List.filter_cons]
    split <;> simp
theorem crs_part_zero (k : Nat) (xs : Block) :
    (partitions k xs).filter (fun b => b.length == 0) =
      if xs.isEmpty then [[]] else [] := by
  cases xs with
  | nil => cases k <;> rfl
  | cons j xs =>
    cases k with
    | zero => rfl
    | succ k =>
      apply List.filter_eq_nil_iff.mpr
      intro b hb
      rw [partitions,List.mem_flatMap] at hb
      obtain ⟨_,_,h⟩ := hb
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
      simp
theorem crs_part_one (k : Nat) (xs : Block) :
    (partitions (k+1) xs).filter (fun b => b.length == 1) =
      if xs.isEmpty then [] else [[xs]] := by
  cases xs with
  | nil => rfl
  | cons j xs =>
    rw [partitions,List.filter_flatMap]
    have u (p : Block × Block) :
        ((partitions k p.2).map ((j::p.1) :: ·)).filter (fun b => b.length == 1) =
          if p.2.isEmpty then [[j::p.1]] else [] := by
      rw [List.filter_map]
      change (((partitions k p.2).filter fun b => b.length == 0).map _) = _
      rw [crs_part_zero]
      split <;> rfl
    rw [crs_flat_single (cuts xs) (fun p => p.2.isEmpty) (fun p => [j::p.1]) _ u,
      crs_cuts_empty]
    rfl
theorem crs_part_two (k i : Nat) (xs : Block) :
    (partitions (k+2) (i::xs)).filter (fun b => b.length == 2) =
      ((cuts xs).filter (fun p => !p.2.isEmpty)).map (fun p => [i::p.1,p.2]) := by
  rw [partitions,List.filter_flatMap]
  apply crs_flat_single
  intro p
  rw [List.filter_map]
  change (((partitions (k+1) p.2).filter fun b => b.length == 1).map _) = _
  rw [crs_part_one]
  cases h : p.2.isEmpty <;> rfl
theorem crs_partition_splits (n s : Nat) (a : Times) (i : Nat) (xs : Block) :
    ((partitions (i::xs).length ((i::xs).map a)).filter
      (fun bs => bs.length == 2 && sigma bs (res n) == s)) =
    (crsSplits n s a i xs).map (fun p => [(i::p.1).map a,p.2.map a]) := by
  have cut_map (ys : Block) :
      cuts (ys.map a) = (cuts ys).map (fun p => (p.1.map a,p.2.map a)) := by
    induction ys with
    | nil => rfl
    | cons j ys ih => simp only [List.map_cons,cuts,List.map_append,List.map_map,ih,Function.comp_def]
  have fuel := partitions_stable ((i::xs).map a) (xs.length+2) (by simp)
  rw [List.length_map] at fuel
  simp only [Bool.and_comm (_ == 2) (_ == s)]
  rw [← fuel,← List.filter_filter,List.map_cons,crs_part_two,cut_map]
  simp [List.filter_map,List.filter_filter,List.map_map,Function.comp_def,
    crsSplits,sigma,res,Bool.and_comm]
theorem crs_split_count (n s : Nat) (a : Times) (i : Nat) (xs : Block) :
    ((partitions (i::xs).length ((i::xs).map a)).filter
      (fun bs => bs.length == 2 && sigma bs (res n) == s)).length =
      (crsSplits n s a i xs).length := by
  rw [crs_partition_splits,List.length_map]
def crsMarks {r : Nat} (f : Fin r → Fin n × Nat) :
    List (Fin r) → List (Fin r × Fin r)
  | [] => []
  | i::xs =>
    ((xs.filter (fun j => offsetYes (f i).1 (f j).1 (f i).2 (f j).2 == 1)).map
      (fun j => (i,j))) ++ crsMarks f xs
theorem crs_marks_size {r : Nat} (f : Fin r → Fin n × Nat) (xs : List (Fin r)) :
    (crsMarks f xs).length = totalMeet (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [crsMarks,List.length_append,List.length_map,ih,List.map_cons,
      totalMeet,meetList,List.filter_map,Function.comp_def]
theorem crs_marks_sound {r : Nat} (f : Fin r → Fin n × Nat) (xs : List (Fin r))
    (ord : xs.Pairwise (· < ·)) (s : span (xs.map f)<n) (p : Fin r × Fin r)
    (h : p ∈ crsMarks f xs) :
    p.1∈xs ∧ p.2∈xs ∧ p.1<p.2 ∧ meetsPool (f p.1) (f p.2) := by
  induction xs with
  | nil => contradiction
  | cons i xs ih =>
    obtain ⟨u,v⟩ := List.pairwise_cons.mp ord
    rw [List.map_cons,show span (f i::xs.map f)=(f i).2+span (xs.map f) by simp [span]] at s
    rw [crsMarks,List.mem_append] at h
    rcases h with h|h
    · obtain ⟨j,k,rfl⟩ := List.mem_map.mp h
      obtain ⟨m,e⟩ := List.mem_filter.mp k
      refine ⟨List.mem_cons_self,List.mem_cons_of_mem _ m,u j m,?_⟩
      have b : (f j).2 ≤ span (xs.map f) :=
        unit_le_mass _ _ (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,rfl⟩)
      apply (offset_iff (f i).1 (f j).1 (f i).2 (f j).2 (by omega)).mpr
      simpa [offsetYes] using e
    · obtain ⟨a,b,c,d⟩ := ih v (by omega) h
      exact ⟨List.mem_cons_of_mem _ a,List.mem_cons_of_mem _ b,c,d⟩
theorem crs_marks_unique {r : Nat} (f : Fin r → Fin n × Nat) (xs : List (Fin r))
    (ord : xs.Pairwise (· < ·)) (nd : xs.Nodup) (s : span (xs.map f)<n) :
    (crsMarks f xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons i xs ih =>
    obtain ⟨_,v⟩ := List.pairwise_cons.mp ord
    obtain ⟨e,u⟩ := List.nodup_cons.mp nd
    have t : span (xs.map f)<n := by simp [span] at s ⊢; omega
    rw [crsMarks,List.nodup_append]
    refine ⟨(u.filter _).map _ (by intro x y h k; exact h (Prod.mk.inj k).2),
      ih v u t,?_⟩
    intro a ha b hb eq
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    subst b
    exact e (crs_marks_sound _ _ v t _ hb).1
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
        (u.1<u.2 ∧ meetsPool (x u.1,g u.1) (x u.2,g u.2)) := by
  let U := List.finRange r
  let b (i : Nat) := if h : i<r then (⟨i,h⟩ : Fin r) else anchor
  have bv (i : Fin r) : b i.val=i := by simp [b,i.isLt]
  let a (i : Nat) := A (b i)
  have ne : U.map Fin.val ≠ [] := by
    intro h
    have e := congrArg List.length h
    simp [U] at e
    have := anchor.isLt
    omega
  obtain ⟨i,xs,e⟩ : ∃ i xs, U.map Fin.val = i::xs := by
    generalize U.map Fin.val=l at *
    cases l with
    | nil => contradiction
    | cons i xs => exact ⟨_,_,rfl⟩
  have nd : (i::xs).Nodup := by
    rw [← e]
    exact (List.nodup_finRange _).map _ (fun _ _ h k => h (Fin.ext k))
  have eq : (i::xs).map a = U.map A := by
    rw [← e,List.map_map]
    exact List.map_congr_left (fun j _ => congrArg A (bv j))
  have sz : (i::xs).length=r := by rw [← e,List.length_map,List.length_finRange]
  have ma : sigma (i::xs) a=2*n+s := by rw [sigma,eq]; exact m
  have q : 2 ≤ (crsSplits n s a i xs).length := by
    rw [← crs_split_count,eq,sz]
    exact many
  obtain ⟨y,h,π,c,t⟩ := crs_read a i xs s hs nd
    (crs_raw_splits _ _ _ _ hs (List.nodup_cons.mp nd).2 ma q)
  obtain ⟨z,k,d,u⟩ := crs_anchor _ _ _ hs _ _ _ c t anchor.val
  let x (l : Fin r) := z l.val
  let g (l : Fin r) := h l.val
  let p (l : Fin r) := b (π l.val)
  have mem (l : Fin r) : l.val ∈ i::xs := by
    rw [← e]
    exact List.mem_map.mpr ⟨l,List.mem_finRange _,rfl⟩
  have hp : (U.map p).Perm U := by
    have pp := d.1.map b
    rw [← e] at pp
    have id : U.map (fun l => l)=U := congrFun List.map_id_fun U
    simpa only [List.map_map,Function.comp_def,bv,id] using pp
  have sg : sigma U g = s := by
    have w := d.2.2.2
    rw [sigma,← e,List.map_map] at w
    exact w
  refine ⟨x,p,g,k,hp,sg,?_,?_⟩
  · intro l
    have w := d.2.2.1 _ (mem l)
    have pl : (p l).val=π l.val := by
      have j := d.1.mem_iff.mp (List.mem_map.mpr ⟨l.val,mem l,rfl⟩)
      rw [← e] at j
      obtain ⟨v,_,ev⟩ := List.mem_map.mp j
      simp only [p,← ev,bv]
    simpa only [x,g,pl,crsEnds,a,bv] using w
  · let f (l : Fin r) := (x l,g l)
    have sw : span (U.map f)<n := by
      change span (U.map fun l => (x l,g l))<n
      simp only [span,List.map_map,Function.comp_def]
      change sigma U g<n
      rwa [sg]
    have len : 2 ≤ (crsMarks f U).length := by
      rw [crs_marks_size]
      rw [crsWalk,← e,List.map_map] at u
      exact u
    have uniq := crs_marks_unique f U (List.pairwise_lt_finRange r) (List.nodup_finRange r) sw
    have sound := crs_marks_sound f U (List.pairwise_lt_finRange r) sw
    generalize crsMarks f U=l at len uniq sound
    match l with
    | [] | [_] => simp at len
    | v::w::l =>
      exact ⟨v,w,fun eq => (List.nodup_cons.mp uniq).1 (by simp [eq]),
        (sound v (by simp)).2.2,(sound w (by simp)).2.2⟩
theorem crs_marks_complete {r : Nat} (f : Fin r → Fin n × Nat) (xs : List (Fin r))
    (ord : xs.Pairwise (· < ·)) (s : span (xs.map f)<n)
    (i j : Fin r) (hi : i ∈ xs) (hj : j ∈ xs) (lt : i < j)
    (h : meetsPool (f i) (f j)) : (i,j) ∈ crsMarks f xs := by
  induction xs with
  | nil => contradiction
  | cons k xs ih =>
    obtain ⟨u,v⟩ := List.pairwise_cons.mp ord
    rw [List.map_cons,show span (f k::xs.map f)=(f k).2+span (xs.map f) by simp [span]] at s
    rw [crsMarks,List.mem_append]
    rcases List.mem_cons.mp hi with rfl|a
    · have b := (List.mem_cons.mp hj).resolve_left (Fin.ne_of_gt lt)
      have c : (f j).2 ≤ span (xs.map f) :=
        unit_le_mass _ _ (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,b,rfl⟩,rfl⟩)
      have e := (offset_iff _ _ _ _ (show (f i).2+(f j).2<n by omega)).mp h
      exact Or.inl (List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨b,by simp [offsetYes,e]⟩,rfl⟩)
    · have b := (List.mem_cons.mp hj).resolve_left (fun e => by have := u _ a; omega)
      exact Or.inr (ih v (by omega) a b)
theorem crs_mark_count {r : Nat} (f : Fin r → Fin n × Nat)
    (s : span ((List.finRange r).map f)<n) (cs : List (Fin r × Fin r))
    (d : cs.Nodup)
    (spec : ∀ t, t ∈ cs ↔ t.1 < t.2 ∧ meetsPool (f t.1) (f t.2)) :
    cs.length = totalMeet ((List.finRange r).map f) := by
  rw [← crs_marks_size]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup d (crs_marks_unique _ _ (List.pairwise_lt_finRange _)
    (List.nodup_finRange _) s)).mpr
  intro t
  rw [spec]
  exact ⟨fun h => crs_marks_complete _ _ (List.pairwise_lt_finRange _) s _ _
    (List.mem_finRange _) (List.mem_finRange _) h.1 h.2,
    fun e => (crs_marks_sound _ _ (List.pairwise_lt_finRange _) s _ e).2.2⟩
end Circle
namespace Circle
def chooseSpc : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => chooseSpc n k + chooseSpc n (k+1)
theorem chooseSpc_zero {n k : Nat} (e : n < k) : chooseSpc n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [chooseSpc]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [chooseSpc,ih (show n < k by omega),ih (show n < k+1 by omega)]
theorem chooseSpc_self (n : Nat) : chooseSpc n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chooseSpc,ih,chooseSpc_zero (Nat.lt_succ_self n)]
theorem chooseSpc_next (n : Nat) : chooseSpc (n+1) n = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chooseSpc,ih,chooseSpc_self]
def fallSpc (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (n-k) * fallSpc n k
theorem chooseSpc_fall (n k : Nat) : factorial k * chooseSpc n k = fallSpc n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [chooseSpc,fallSpc]
  | succ n ih =>
    cases k with
    | zero => simp [chooseSpc,fallSpc,factorial]
    | succ k =>
      rw [chooseSpc,Nat.mul_add,ih,factorial,Nat.mul_assoc,ih,fallSpc]
      by_cases h : k ≤ n
      · have e : fallSpc (n+1) (k+1) = (n+1) * fallSpc n k := by
          clear ih h
          induction k with
          | zero => simp [fallSpc]
          | succ j hj =>
            rw [fallSpc,hj,fallSpc,Nat.succ_sub_succ_eq_sub]
            ac_rfl
        rw [e,← Nat.add_mul,show k+1+(n-k)=n+1 by omega]
      · rw [← ih,chooseSpc_zero (show n < k by omega),fallSpc]
        simp [show n+1-k=0 by omega]
theorem nodupMapSpc {α β : Type} {L : List α} (f : α → β)
    (nd : L.Nodup) (inj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a=b) :
    (L.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact nd.imp_of_mem (fun ha hb ne e => ne (inj _ ha _ hb e))
theorem subsetSpc {α : Type} {L R : List α} (nd : L.Nodup) (sub : ∀ a ∈ L, a ∈ R) :
    L.length ≤ R.length := by
  classical
  induction L generalizing R with
  | nil => simp
  | cons a L ih =>
    obtain ⟨m,q⟩ := List.nodup_cons.mp nd
    have h := sub a List.mem_cons_self
    have e := ih (R := R.erase a) q (fun b hb =>
      (List.mem_erase_of_ne (show b ≠ a by rintro rfl; exact m hb)).mpr
        (sub b (List.mem_cons_of_mem a hb)))
    rw [List.length_erase_of_mem h] at e
    have := List.length_pos_of_mem h
    simp only [List.length_cons]
    omega
def addSpc : Nat → Nat → Block → Block
  | _, _, [] => []
  | 0, b, x::xs => (x+b)::xs
  | k+1, b, x::xs => x :: addSpc k b xs
theorem addSpc_inj (k b : Nat) (xs ys : Block) :
    addSpc k b xs = addSpc k b ys → xs=ys := by
  induction k generalizing xs ys with
  | zero => cases xs <;> cases ys <;> simp [addSpc]
  | succ k ih =>
    cases xs <;> cases ys <;> simp [addSpc]
    grind
def posSpc (xs : Block) := ∀ a ∈ xs, 0 < a
def compsSpc : Nat → Nat → List Block
  | 0, 0 => [[]]
  | 0, _+1 => []
  | _+1, 0 => []
  | r+1, t+1 => (compsSpc r t).map (1 :: ·) ++
      (compsSpc (r+1) t).map (addSpc 0 1)
theorem mem_compsSpc (r t : Nat) (xs : Block) :
    xs ∈ compsSpc r t ↔ xs.length = r ∧ xs.sum = t ∧ posSpc xs := by
  induction t generalizing r xs with
  | zero =>
    cases r <;> cases xs with
    | nil => simp [compsSpc,posSpc]
    | cons a l =>
      simp [compsSpc,posSpc] <;> omega
  | succ t ih =>
    cases r with
    | zero => cases xs <;> simp [compsSpc]
    | succ r =>
      rw [compsSpc,List.mem_append,List.mem_map,List.mem_map]
      constructor
      · rintro (⟨l,m,rfl⟩ | ⟨l,m,rfl⟩)
        · obtain ⟨q,g,h⟩ := (ih _ _).mp m
          simp [q,g,posSpc, Nat.add_comm]
          exact h
        · obtain ⟨q,g,h⟩ := (ih _ _).mp m
          cases l with
          | nil => simp at q
          | cons a l =>
            simp only [addSpc,List.length_cons,List.sum_cons] at *
            refine ⟨q,by omega,?_⟩
            simp [posSpc] at *
            exact h.2
      · cases xs with
        | nil => simp
        | cons a l =>
          simp only [List.length_cons,List.sum_cons,posSpc,List.forall_mem_cons]
          rintro ⟨e,g,h,p⟩
          by_cases one : a=1
          · subst a
            exact Or.inl ⟨l,(ih _ _).mpr ⟨by omega, by omega,p⟩,rfl⟩
          · refine Or.inr ⟨(a-1)::l,(ih _ _).mpr ⟨e,?_,?_⟩,?_⟩
            · rw [List.sum_cons]; omega
            · simp only [posSpc,List.forall_mem_cons]; exact ⟨by omega,p⟩
            · simp [addSpc,show a-1+1=a by omega]
theorem nodup_compsSpc (r t : Nat) : (compsSpc r t).Nodup := by
  induction t generalizing r with
  | zero => cases r <;> simp [compsSpc]
  | succ t ih =>
    cases r with
    | zero => simp [compsSpc]
    | succ r =>
      rw [compsSpc,List.nodup_append]
      refine ⟨nodupMapSpc _ (ih _) (by simp),nodupMapSpc _ (ih _) (fun a _ b _ => addSpc_inj _ _ a b),?_⟩
      intro a ha b hb
      obtain ⟨xs,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨ys,hm,rfl⟩ := List.mem_map.mp hb
      obtain ⟨u,_,p⟩ := (mem_compsSpc _ _ _).mp hm
      cases ys with
      | nil => simp at u
      | cons y ys =>
        have := p y List.mem_cons_self
        simp [addSpc]
        omega
theorem count_compsSpc (r t : Nat) (h : 0<r) (ht : 0<t) :
    (compsSpc r t).length = chooseSpc (t-1) (r-1) := by
  induction t generalizing r with
  | zero => omega
  | succ t ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [compsSpc,List.length_append,List.length_map,List.length_map]
      cases t with
      | zero => cases r <;> simp [compsSpc,chooseSpc]
      | succ t =>
        rw [ih (r+1) (by omega) (by omega)]
        cases r with
        | zero => simp [compsSpc,chooseSpc]
        | succ r => rw [ih (r+1) (by omega) (by omega)]; simp [chooseSpc]
def weakSpc (r t : Nat) := (compsSpc r (t+r)).map (List.map Nat.pred)
theorem shiftSumSpc (xs : Block) (b : Nat) :
    (xs.map (· + b)).sum = xs.sum + xs.length*b := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.succ_mul,List.sum_cons]
    omega
theorem shiftPosSpc (xs : Block) (h : posSpc xs) :
    (xs.map Nat.pred).map (· + 1) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [posSpc,List.forall_mem_cons] at h
    rw [List.map_cons,List.map_cons,ih h.2, show x.pred+1=x from Nat.succ_pred_eq_of_pos h.1]
theorem mem_weakSpc (r t : Nat) (xs : Block) :
    xs ∈ weakSpc r t ↔ xs.length = r ∧ xs.sum = t := by
  rw [weakSpc,List.mem_map]
  constructor
  · rintro ⟨ys,m,rfl⟩
    obtain ⟨p,q,h⟩ := (mem_compsSpc _ _ _).mp m
    have e := shiftSumSpc (ys.map Nat.pred) 1
    rw [shiftPosSpc ys h,List.length_map] at e
    rw [List.length_map]
    omega
  · rintro ⟨p,q⟩
    refine ⟨xs.map (·+1),(mem_compsSpc _ _ _).mpr ?_,?_⟩
    · rw [List.length_map,shiftSumSpc]
      simp [p,q,posSpc]
    · simp [Function.comp_def]
theorem nodup_weakSpc (r t : Nat) : (weakSpc r t).Nodup := by
  apply nodupMapSpc _ (nodup_compsSpc _ _)
  intro a ha b hb e
  have q := congrArg (List.map (·+1)) e
  rw [shiftPosSpc a ((mem_compsSpc _ _ _).mp ha).2.2,
    shiftPosSpc b ((mem_compsSpc _ _ _).mp hb).2.2] at q
  exact q
theorem count_weakSpc (r t : Nat) (h : 0 < r) :
    (weakSpc r t).length = chooseSpc (t+r-1) (r-1) := by
  rw [weakSpc,List.length_map,count_compsSpc r (t+r) h (by omega)]
def capSpc (n : Nat) : Nat → Block → Bool
  | 0, _ => true
  | _+1, [] => true
  | k+1, x::xs => decide (x < n) && capSpc n k xs
def boundedSpc (n k r t : Nat) := (compsSpc r t).filter (capSpc n k)
def admSpc (n r s : Nat) := boundedSpc n r r (2*n+s)
theorem capSpc_all (n : Nat) (xs : Block) :
    capSpc n xs.length xs ↔ ∀ x ∈ xs, x < n := by
  induction xs <;> simp_all [capSpc]
theorem admSpc_iff (n r s : Nat) (xs : Block) :
    xs ∈ admSpc n r s ↔ xs.length = r ∧ xs.sum = 2*n+s ∧
      ∀ a ∈ xs, 0 < a ∧ a < n := by
  rw [admSpc,boundedSpc,List.mem_filter,mem_compsSpc]
  by_cases e : xs.length = r
  · subst r
    rw [capSpc_all]
    unfold posSpc
    grind
  · simp [e]
theorem boundedSpc_nodup (n k r t : Nat) : (boundedSpc n k r t).Nodup :=
  (nodup_compsSpc r t).filter _
theorem capSpc_push (n k : Nat) (xs : Block) (h : k < xs.length)
    (p : posSpc xs) (c : capSpc n k xs) :
    (addSpc k (n-1) xs).length = xs.length ∧
    (addSpc k (n-1) xs).sum = xs.sum + (n-1) ∧
    posSpc (addSpc k (n-1) xs) ∧
    capSpc n k (addSpc k (n-1) xs) ∧ ¬capSpc n (k+1) (addSpc k (n-1) xs) := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      simp [addSpc,capSpc,posSpc] at *
      grind
  | succ k ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      simp only [capSpc,Bool.and_eq_true,decide_eq_true_eq,posSpc,List.forall_mem_cons,
        List.length_cons] at c p h
      obtain ⟨l,m,u,v,w⟩ := ih xs (by omega) p.2 c.2
      simp only [addSpc,capSpc,Bool.and_eq_true,decide_eq_true_eq,posSpc,List.forall_mem_cons,
        List.sum_cons,List.length_cons]
      exact ⟨by omega,by omega,⟨p.1,u⟩,⟨c.1,v⟩,fun e => w e.2⟩
theorem capSpc_pull (n k : Nat) (xs : Block) (p : posSpc xs) (c : capSpc n k xs) :
    capSpc n (k+1) xs ∨
    ∃ ys, ys.length = xs.length ∧ ys.sum + (n-1) = xs.sum ∧ posSpc ys ∧
      capSpc n k ys ∧ addSpc k (n-1) ys = xs := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => left; rfl
    | cons x xs =>
      by_cases e : x < n
      · left; simp [capSpc,e]
      right
      refine ⟨(x-(n-1))::xs,?_⟩
      simp only [List.length_cons,List.sum_cons,posSpc,List.forall_mem_cons,capSpc,addSpc] at *
      grind
  | succ k ih =>
    cases xs with
    | nil => left; rfl
    | cons x xs =>
      simp only [capSpc,Bool.and_eq_true,decide_eq_true_eq,posSpc,List.forall_mem_cons] at c p
      rcases ih xs p.2 c.2 with e|⟨ys,l,u,v,w,q⟩
      · left; simp [capSpc,c.1,e]
      right
      refine ⟨x::ys,?_⟩
      simp only [capSpc,Bool.and_eq_true,decide_eq_true_eq,addSpc,List.sum_cons,
        List.length_cons,posSpc,List.forall_mem_cons] at *
      grind
theorem capSpc_down (n k : Nat) (xs : Block) (e : capSpc n (k+1) xs) :
    capSpc n k xs := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [capSpc,Bool.and_eq_true] at *
      exact ⟨e.1,ih _ e.2⟩
theorem boundedSpc_step (n k r t : Nat) (h : k<r) :
    (boundedSpc n (k+1) r (t+(n-1))).length + (boundedSpc n k r t).length =
      (boundedSpc n k r (t+(n-1))).length := by
  let A := boundedSpc n (k+1) r (t+(n-1))
  let B := (boundedSpc n k r t).map (addSpc k (n-1))
  let C := boundedSpc n k r (t+(n-1))
  have ab (x) (m : x ∈ B) : x ∈ C ∧ ¬capSpc n (k+1) x := by
    obtain ⟨ys,y,rfl⟩ := List.mem_map.mp m
    obtain ⟨p,c⟩ := List.mem_filter.mp y
    obtain ⟨u,v,w⟩ := (mem_compsSpc _ _ _).mp p
    obtain ⟨l,s,z,d,e⟩ := capSpc_push n k ys (by omega) w c
    exact ⟨List.mem_filter.mpr ⟨(mem_compsSpc _ _ _).mpr ⟨l.trans u,by omega,z⟩,d⟩,e⟩
  have nd : (A ++ B).Nodup := by
    rw [List.nodup_append]
    refine ⟨boundedSpc_nodup _ _ _ _,nodupMapSpc _ (boundedSpc_nodup _ _ _ _)
      (fun x _ y _ => addSpc_inj _ _ x y),?_⟩
    rintro x a y b rfl
    exact (ab x b).2 (List.mem_filter.mp a).2
  have e : (A ++ B).length = C.length := by
    apply Nat.le_antisymm
    · apply subsetSpc nd
      intro x m
      rcases List.mem_append.mp m with a|b
      · obtain ⟨p,c⟩ := List.mem_filter.mp a
        exact List.mem_filter.mpr ⟨p,capSpc_down _ _ _ c⟩
      · exact (ab x b).1
    · apply subsetSpc (boundedSpc_nodup _ _ _ _)
      intro x m
      obtain ⟨p,c⟩ := List.mem_filter.mp m
      obtain ⟨u,v,w⟩ := (mem_compsSpc _ _ _).mp p
      rw [List.mem_append]
      rcases capSpc_pull n k x w c with d|⟨ys,l,g,z,j,a⟩
      · exact Or.inl (List.mem_filter.mpr ⟨p,d⟩)
      · exact Or.inr (List.mem_map.mpr ⟨ys,List.mem_filter.mpr
          ⟨(mem_compsSpc _ _ _).mpr ⟨l.trans u,by omega,z⟩,j⟩,a⟩)
  rw [List.length_append,List.length_map] at e
  exact e
theorem capSpc_early (n k : Nat) (xs : Block) (p : posSpc xs)
    (h : xs.sum+1 < n + xs.length) : capSpc n k xs := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have aux (l : Block) (q : posSpc l) : l.length ≤ l.sum := by
        induction l with
        | nil => simp
        | cons y l j =>
          simp only [posSpc,List.forall_mem_cons] at q
          have := j q.2
          rw [List.length_cons,List.sum_cons]; omega
      simp only [List.sum_cons,List.length_cons,posSpc,List.forall_mem_cons] at h p
      have := aux xs p.2
      simp only [capSpc,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨by omega,ih _ p.2 (by omega)⟩
theorem boundedSpc_base (n k r t : Nat) (hr : 0<r) (ht : 0<t)
    (h : k=0 ∨ t+1<n+r) :
    (boundedSpc n k r t).length = chooseSpc (t-1) (r-1) := by
  have e : boundedSpc n k r t = compsSpc r t := by
    rw [boundedSpc,List.filter_eq_self]
    intro x m
    obtain ⟨q,s,p⟩ := (mem_compsSpc _ _ _).mp m
    rcases h with rfl|h
    · rfl
    · exact capSpc_early _ _ _ p (by omega)
  rw [e,count_compsSpc _ _ hr ht]
theorem chooseSpc_one (k : Nat) : chooseSpc k 1 = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [chooseSpc,chooseSpc,ih,Nat.add_comm]
theorem boundedSpc_low (n k r s : Nat) (h : k ≤ r) (hr : 3 ≤ r) (hs : s<n) :
    (boundedSpc n k r (n+s+1)).length + k*chooseSpc (s+1) (r-1) =
      chooseSpc (n+s) (r-1) := by
  induction k with
  | zero => simp [boundedSpc_base n 0 r (n+s+1) (by omega) (by omega) (Or.inl rfl)]
  | succ k ih =>
    have e := boundedSpc_step n k r (s+2) h
    rw [show s+2+(n-1)=n+s+1 by omega,boundedSpc_base n k r (s+2) (by omega) (by omega)
      (Or.inr (by omega)),show s+2-1=s+1 by omega] at e
    rw [Nat.succ_mul]
    have := ih (by omega)
    omega
theorem boundedSpc_high (n k r s : Nat) (h : k ≤ r) (hr : 3 ≤ r) (hs : s<n) :
    (boundedSpc n k r (2*n+s)).length + k*chooseSpc (n+s) (r-1) =
      chooseSpc (2*n+s-1) (r-1) + chooseSpc k 2 * chooseSpc (s+1) (r-1) := by
  induction k with
  | zero => simp [boundedSpc_base n 0 r (2*n+s) (by omega) (by omega) (Or.inl rfl),chooseSpc]
  | succ k ih =>
    have e := boundedSpc_step n k r (n+s+1) h
    rw [show n+s+1+(n-1)=2*n+s by omega] at e
    have := ih (by omega)
    have := boundedSpc_low n k r s (by omega) hr hs
    rw [Nat.succ_mul k,show chooseSpc (k+1) 2 = k+chooseSpc k 2 by rw [chooseSpc,chooseSpc_one],
      Nat.add_mul k]
    omega
theorem count_admSpc (n r s : Nat) (hr : 3 ≤ r) (hs : s<n) :
    (admSpc n r s).length + r*chooseSpc (n+s) (r-1) =
      chooseSpc (2*n+s-1) (r-1) + chooseSpc r 2 * chooseSpc (s+1) (r-1) :=
  boundedSpc_high n r r s (Nat.le_refl _) hr hs
def masksSpc := allMasks
def weaveSpc : List Bool → Block → Block → Block
  | true::l, x::xs, ys => x::weaveSpc l xs ys
  | false::l, xs, y::ys => y::weaveSpc l xs ys
  | _, _, _ => []
theorem mask_weaveSpc (a : Block) (m : List Bool) (h : m.length=a.length) :
    m.count true = (splitMask a m).1.length ∧
    weaveSpc m (splitMask a m).1 (splitMask a m).2 = a := by
  induction a generalizing m with
  | nil => simp at h; simp [h,splitMask,weaveSpc]
  | cons z a ih =>
    cases m with
    | nil => simp at h
    | cons b m =>
      obtain ⟨e,q⟩ := ih m (by simpa using h)
      cases b <;> simp [splitMask,weaveSpc,e,q]
theorem mask_cutsSpc (a x y : Block) (p : (x,y) ∈ cuts a) :
    ∃ m ∈ masksSpc a.length, m.count true = x.length ∧ weaveSpc m x y = a := by
  rw [mask_cuts] at p
  obtain ⟨m,h,q⟩ := List.mem_map.mp p
  have e := mask_weaveSpc a m ((mask_members _ _).mp h)
  rw [q] at e
  exact ⟨m,h,e⟩
theorem masks_lengthSpc (r : Nat) : (masksSpc r).length = 2^r := by
  induction r with
  | zero => rfl
  | succ r ih => unfold masksSpc at *; simp [allMasks,ih,Nat.pow_succ]; omega
theorem flat_sizeSpc {α β : Type} (l : List α) (f : α → List β) (m : Nat)
    (h : ∀ x ∈ l, (f x).length = m) :
    (l.flatMap f).length = l.length * m := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,h _ List.mem_cons_self,
      ih (fun y p => h _ (List.mem_cons_of_mem x p)),List.length_cons,Nat.succ_mul,Nat.add_comm]
def wordsSpc (n : Nat) : Nat → List Block
  | 0 => [[]]
  | k+1 => (List.range n).flatMap fun x => (wordsSpc n k).map (x :: ·)
theorem words_lengthSpc (n k : Nat) : (wordsSpc n k).length = n^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [wordsSpc,flat_sizeSpc _ _ (n^k) (by simp [ih]),List.length_range,Nat.pow_succ,Nat.mul_comm]
theorem words_memSpc (n k : Nat) (xs : Block) :
    xs ∈ wordsSpc n k ↔ xs.length = k ∧ ∀ x ∈ xs, x < n := by
  induction k generalizing xs with
  | zero => cases xs <;> simp [wordsSpc]
  | succ k ih =>
    cases xs with
    | nil => simp [wordsSpc]
    | cons x xs =>
      simp only [wordsSpc,List.mem_flatMap,List.mem_map,List.mem_range,ih,List.cons.injEq,
        List.length_cons,List.forall_mem_cons]
      grind
def sumsSpc (n s : Nat) : Block :=
  (List.range 3).flatMap fun j => (List.range (s+1)).map (fun b => j*n+b)
theorem sums_countSpc (n s : Nat) : (sumsSpc n s).length = 3*(s+1) := by
  rw [sumsSpc,flat_sizeSpc _ _ (s+1) (by simp),List.length_range]
theorem sums_coverSpc (n s t : Nat) (hs : s<n) (u : t ≤ 2*n+s) (p : t%n ≤ s) :
    t ∈ sumsSpc n s := by
  have e := Nat.div_add_mod t n
  have q : t/n < 3 := by
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  refine List.mem_flatMap.mpr ⟨t/n,List.mem_range.mpr q,
    List.mem_map.mpr ⟨t%n,List.mem_range.mpr (by omega),?_⟩⟩
  rw [Nat.mul_comm]; exact e
def decodeSpc (n s : Nat) (m : List Bool) (t : Nat) (w : Block) : Block :=
  let u := w.take (m.count true - 1)
  let v := w.drop (m.count true - 1)
  weaveSpc m ((t-u.sum)::u) ((2*n+s-t-v.sum)::v)
def overSpc (n r s : Nat) :=
  (masksSpc r).flatMap fun m =>
    (sumsSpc n s).flatMap fun t => (wordsSpc n (r-2)).map (decodeSpc n s m t)
theorem over_countSpc (n r s : Nat) :
    (overSpc n r s).length = 2^r * (3*(s+1)) * n^(r-2) := by
  rw [overSpc,flat_sizeSpc _ _ (3*(s+1)*n^(r-2)),masks_lengthSpc,Nat.mul_assoc (2^r)]
  intro x _
  rw [flat_sizeSpc _ _ (n^(r-2)),sums_countSpc]
  simp [words_lengthSpc]
theorem cuts_memSpc (a x y : Block) (p : (x,y) ∈ cuts a) (z : Nat) (h : z ∈ x ∨ z ∈ y) :
    z ∈ a := by
  induction a generalizing x y with
  | nil => simp [cuts] at p; simp [p.1,p.2] at h
  | cons k a ih =>
    simp only [cuts,List.mem_append,List.mem_map] at p
    rcases p with ⟨⟨u,v⟩,p,hp⟩|⟨⟨u,v⟩,p,hp⟩ <;>
      cases hp <;> simp only [List.mem_cons] at h ⊢ <;> grind
def splitSpc (n s : Nat) (a : Block) : Bool :=
  (cuts a).any fun p => !p.1.isEmpty && !p.2.isEmpty && decide (res n p.1 ≤ s)
theorem split_iffSpc (n s : Nat) (a : Block) :
    splitSpc n s a ↔ ∃ x y, (x,y) ∈ cuts a ∧ x ≠ [] ∧ y ≠ [] ∧ x.sum % n ≤ s := by
  simp only [splitSpc,List.any_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    List.isEmpty_eq_false_iff,res]
  constructor
  · rintro ⟨⟨x,y⟩,p,⟨u,v⟩,e⟩; exact ⟨x,y,p,u,v,of_decide_eq_true e⟩
  · rintro ⟨x,y,p,u,v,e⟩; exact ⟨(x,y),p,⟨u,v⟩,decide_eq_true e⟩
theorem cut_decodeSpc (n r s : Nat) (a x y : Block) (b : List Bool)
    (p : a ∈ admSpc n r s) (m : (x,y) ∈ cuts a) (u : x ≠ []) (v : y ≠ [])
    (c : b.count true = x.length) (w : weaveSpc b x y = a) :
    a ∈ (wordsSpc n (r-2)).map (decodeSpc n s b x.sum) := by
  obtain ⟨l,g,d⟩ := (admSpc_iff _ _ _ _).mp p
  obtain ⟨q,f⟩ := split_data a (x,y) m
  cases x with
  | nil => contradiction
  | cons x xs =>
    cases y with
    | nil => contradiction
    | cons y ys =>
      simp only [List.sum_cons,List.length_cons] at q f c
      refine List.mem_map.mpr ⟨xs++ys,?_,?_⟩
      · rw [words_memSpc,List.length_append]
        refine ⟨by omega,?_⟩
        intro z hz
        apply (d _ (cuts_memSpc _ _ _ m z ?_)).2
        simp only [List.mem_append] at hz
        simp only [List.mem_cons]
        grind
      · simp only [decodeSpc,List.sum_cons,c,Nat.add_sub_cancel,List.take_left,List.drop_left]
        rw [show 2*n+s-(x+xs.sum)-ys.sum=y by omega]
        exact w
theorem fixed_boundSpc (n r s t : Nat) (b : List Bool) (l : b.length=r) :
    ((admSpc n r s).filter (fun a =>
      let p := splitMask a b
      !p.1.isEmpty && !p.2.isEmpty && (p.1.sum == t))).length ≤ n^(r-2) := by
  have size : ((wordsSpc n (r-2)).map (decodeSpc n s b t)).length = n^(r-2) := by
    rw [List.length_map,words_lengthSpc]
  rw [← size]
  apply subsetSpc ((boundedSpc_nodup _ _ _ _).filter _)
  intro a ha
  obtain ⟨p,q⟩ := List.mem_filter.mp ha
  have h := ((admSpc_iff _ _ _ _).mp p).1
  have w := mask_weaveSpc a b (l.trans h.symm)
  have m : splitMask a b ∈ cuts a := by
    rw [mask_cuts]
    exact List.mem_map.mpr ⟨b,(mask_members _ _).mpr (l.trans h.symm),rfl⟩
  simp only [Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,beq_iff_eq] at q
  rw [← q.2]
  exact cut_decodeSpc n r s a _ _ b p m q.1.1 q.1.2 w.1 w.2
theorem over_allSpc (n r s : Nat) (hs : s<n) (a : Block)
    (p : a ∈ admSpc n r s) (h : splitSpc n s a) : a ∈ overSpc n r s := by
  obtain ⟨l,g,_⟩ := (admSpc_iff _ _ _ _).mp p
  obtain ⟨x,y,m,u,v,e⟩ := (split_iffSpc _ _ _).mp h
  have q : x.sum+y.sum=a.sum := (split_data a (x,y) m).1
  obtain ⟨b,hb,c,w⟩ := mask_cutsSpc a x y m
  rw [l] at hb
  exact List.mem_flatMap.mpr ⟨b,hb,List.mem_flatMap.mpr ⟨x.sum,
    sums_coverSpc n s _ hs (by omega) e,cut_decodeSpc n r s a x y b p m u v c w⟩⟩
theorem split_boundSpc (n r s : Nat) (hs : s<n) :
    ((admSpc n r s).filter (splitSpc n s)).length ≤ 2^r * (3*(s+1)) * n^(r-2) := by
  rw [← over_countSpc]
  apply subsetSpc ((boundedSpc_nodup _ _ _ _).filter _)
  intro a m
  obtain ⟨p,h⟩ := List.mem_filter.mp m
  exact over_allSpc n r s hs a p h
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
    x+s<n ∧ ∀ y ∈ ys, x+s<y := by
  induction ys generalizing x with
  | nil => simp [legsSpc] at *; exact h
  | cons y ys ih =>
    rw [legsSpc] at h
    obtain ⟨e,f⟩ := ih y h.2
    rw [List.forall_mem_cons]
    exact ⟨by omega,h.1,fun z hz => Nat.lt_trans (by omega) (f z hz)⟩
theorem legs_orderSpc (n s x : Nat) (ys : Block) :
    legsSpc n s x ys ↔ (∀ y ∈ x::ys, y+s<n) ∧
      (x::ys).Pairwise (fun u v => u+s<v) := by
  induction ys generalizing x with
  | nil => simp [legsSpc]
  | cons y ys ih =>
    rw [List.forall_mem_cons,List.pairwise_cons,← and_assoc]
    constructor
    · intro e
      obtain ⟨p,q⟩ := legs_lowerSpc n s x _ e
      rw [legsSpc] at e
      obtain ⟨a,b⟩ := (ih y).mp e.2
      exact ⟨⟨⟨p,a⟩,q⟩,b⟩
    · rintro ⟨⟨⟨_,a⟩,q⟩,b⟩
      exact ⟨q y List.mem_cons_self,(ih y).mpr ⟨a,b⟩⟩
theorem legs_buildSpc (n s x : Nat) (ys : Block) (h : legsSpc n s x ys) :
    (distSpc n s x ys).length = ys.length+1 ∧ posSpc (distSpc n s x ys) ∧
    x+(ys.length+1)*s+(distSpc n s x ys).sum=n ∧ sitesSpc s x (distSpc n s x ys)=ys := by
  induction ys generalizing x with
  | nil =>
    rw [legsSpc] at h
    simp [distSpc,posSpc,sitesSpc]
    omega
  | cons y ys ih =>
    rw [legsSpc] at h
    obtain ⟨p,q,e,f⟩ := ih y h.2
    rw [distSpc,List.length_cons,List.length_cons,List.sum_cons,Nat.succ_mul (ys.length+1)]
    refine ⟨by omega,?_,by omega,?_⟩
    · simp only [posSpc,List.forall_mem_cons]
      exact ⟨by omega,q⟩
    · generalize distSpc n s y ys = a at *
      cases a with
      | nil => simp at p
      | cons b l =>
        rw [sitesSpc,show x+s+(y-x-s)=y by omega,f]
theorem legs_distSpc (n s x : Nat) (as : Block) (p : posSpc as)
    (q : as ≠ []) (e : x+as.length*s+as.sum=n) :
    (sitesSpc s x as).length+1 = as.length ∧ legsSpc n s x (sitesSpc s x as) ∧
      distSpc n s x (sitesSpc s x as)=as := by
  induction as generalizing x with
  | nil => contradiction
  | cons a l ih =>
    simp only [posSpc,List.forall_mem_cons] at p
    cases l with
    | nil =>
      simp only [List.sum_cons,List.sum_nil,List.length_cons,List.length_nil] at e
      simp [sitesSpc,legsSpc,distSpc]
      omega
    | cons b l =>
      rw [List.length_cons,Nat.succ_mul,List.sum_cons] at e
      obtain ⟨d,h,g⟩ := ih (x+s+a) p.2 (by simp) (by omega)
      rw [sitesSpc,legsSpc,distSpc,List.length_cons,List.length_cons,g,d]
      exact ⟨rfl,⟨by omega,h⟩,by congr 1; omega⟩
def rowsSpc (n r s : Nat) := (compsSpc r (n-r*s)).map (sitesSpc s 0)
theorem gap_dataSpc (n r s : Nat) (hr : 0<r) (a : Block) (h : a ∈ compsSpc r (n-r*s)) :
    (sitesSpc s 0 a).length+1=r ∧ legsSpc n s 0 (sitesSpc s 0 a) ∧
      distSpc n s 0 (sitesSpc s 0 a)=a := by
  obtain ⟨l,e,p⟩ := (mem_compsSpc _ _ _).mp h
  have u : 0<a.sum := by
    cases a with
    | nil => simp at l; omega
    | cons a as => have := p a List.mem_cons_self; rw [List.sum_cons]; omega
  have g := legs_distSpc n s 0 a p (fun f => by simp [f] at u) (by rw [l]; omega)
  rwa [l] at g
theorem rows_nodupSpc (n r s : Nat) (hr : 0<r) : (rowsSpc n r s).Nodup := by
  apply nodupMapSpc _ (nodup_compsSpc _ _)
  intro a ha b hb e
  have q := (gap_dataSpc n r s hr a ha).2.2
  rw [e,(gap_dataSpc n r s hr b hb).2.2] at q
  exact q.symm
theorem rows_memSpc (n r s : Nat) (hr : 0<r) (ys : Block) :
    ys ∈ rowsSpc n r s ↔ ys.length+1=r ∧ legsSpc n s 0 ys := by
  rw [rowsSpc,List.mem_map]
  constructor
  · rintro ⟨a,p,rfl⟩
    obtain ⟨l,h,_⟩ := gap_dataSpc n r s hr a p
    exact ⟨l,h⟩
  · rintro ⟨l,h⟩
    obtain ⟨q,u,e,v⟩ := legs_buildSpc n s 0 ys h
    rw [l] at e
    exact ⟨_,(mem_compsSpc _ _ _).mpr ⟨by omega,by omega,u⟩,v⟩
theorem rows_countSpc (n r s : Nat) (hr : 2 ≤ r) :
    (rowsSpc n r s).length = chooseSpc (n-r*s-1) (r-1) := by
  rw [rowsSpc,List.length_map]
  by_cases h : 0<n-r*s
  · exact count_compsSpc _ _ (by omega) h
  · rw [chooseSpc_zero (show n-r*s-1 < r-1 by omega),show n-r*s=0 by omega]
    cases r with
    | zero => omega
    | succ r => rfl
theorem nodupFlatSpc {α β : Type} (l : List α) (f : α → List β) (q : l.Nodup)
    (nd : ∀ x ∈ l, (f x).Nodup)
    (dis : ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ f x, z ∈ f y → x=y) : (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨m,d⟩ := List.nodup_cons.mp q
    rw [List.flatMap_cons,List.nodup_append]
    simp only [List.forall_mem_cons] at nd dis
    refine ⟨nd.1,ih d nd.2 (fun y hy => (dis.2 y hy).2),?_⟩
    rintro z hz a ha rfl
    obtain ⟨y,p,u⟩ := List.mem_flatMap.mp ha
    exact m ((dis.1.2 y p _ hz u).symm ▸ p)
def anchorSpc (n r : Nat) := (wordsSpc n (r-1)).map (0 :: ·)
theorem nodup_wordsSpc (n k : Nat) : (wordsSpc n k).Nodup := by
  induction k with
  | zero => simp [wordsSpc]
  | succ k ih =>
    rw [wordsSpc]
    apply nodupFlatSpc _ _ List.nodup_range
    · intro x _
      exact nodupMapSpc _ ih (by simp)
    · intro x _ y _ z hx hy
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,_,e⟩ := List.mem_map.mp hy
      exact (List.cons.inj e).1.symm
theorem nodup_anchorSpc (n r : Nat) : (anchorSpc n r).Nodup :=
  nodupMapSpc _ (nodup_wordsSpc _ _) (by simp)
theorem count_anchorSpc (n r : Nat) : (anchorSpc n r).length = n^(r-1) := by
  rw [anchorSpc,List.length_map,words_lengthSpc]
def shuffleSpc (ys : Block) :=
  (schedules (fun _ => 0) ys (List.replicate ys.length 0)).map (0 :: ·)
theorem shuffle_memSpc (a ys : Block) :
    a ∈ shuffleSpc ys ↔ ∃ xs, a=0::xs ∧ xs.Perm ys := by
  have eq (xs) : xs ∈ schedules (fun _ => 0) ys (List.replicate ys.length 0) ↔
      xs.Perm ys := by
    rw [schedule_iff _ _ _ _ (by simp)]
    refine and_iff_left_of_imp (fun h => ?_)
    rw [← h.length_eq]
    clear h
    induction xs <;> simp_all [List.replicate_succ,allowedD]
  rw [shuffleSpc,List.mem_map]
  simp only [eq]
  grind
theorem shuffle_sizeSpc (ys : Block) : (shuffleSpc ys).length = factorial ys.length := by
  rw [shuffleSpc,List.length_map]
  generalize e : ys.length = k
  induction k generalizing ys with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,schedules,flat_sizeSpc _ _ (factorial k)]
    · rw [show readyD (fun _ => 0) ys 0 = ys by simp [readyD],e,factorial]
    · intro i h
      rw [List.length_map,ih]
      rw [List.length_erase_of_mem ((ready_iff _ _ _ _).mp h).1,e]
      simp
def startsSpc (n r s : Nat) := (rowsSpc n r s).flatMap shuffleSpc
theorem mem_startsSpc (n r s : Nat) (a : Block) (hr : 0<r) :
    a ∈ startsSpc n r s ↔ ∃ u v : Block, a=0::u ∧ u.Perm v ∧ (0::v).length=r ∧
      (∀ x ∈ 0::v, x+s<n) ∧ (0::v).Pairwise (fun x y => x+s<y) := by
  rw [startsSpc,List.mem_flatMap]
  simp only [rows_memSpc n r s hr,shuffle_memSpc,legs_orderSpc,List.length_cons]
  constructor
  · rintro ⟨v,⟨l,g⟩,u,e,p⟩
    exact ⟨u,v,e,p,l,g⟩
  · rintro ⟨u,v,e,p,l,g⟩
    exact ⟨v,⟨l,g⟩,u,e,p⟩
theorem subset_startsSpc (n r s : Nat) (hr : 0<r) : startsSpc n r s ⊆ anchorSpc n r := by
  intro a h
  obtain ⟨u,v,rfl,p,l,b,_⟩ := (mem_startsSpc n r s _ hr).mp h
  refine List.mem_map.mpr ⟨u,(words_memSpc _ _ _).mpr ⟨?_,?_⟩,rfl⟩
  · rw [p.length_eq,← l]; simp
  · intro x hx
    have := b x (List.mem_cons_of_mem 0 (p.mem_iff.mp hx))
    omega
theorem nodup_startsSpc (n r s : Nat) (hr : 0<r) : (startsSpc n r s).Nodup := by
  have ord (v) (h : v ∈ rowsSpc n r s) : v.Pairwise (fun x y => x+s<y) :=
    (List.pairwise_cons.mp ((legs_orderSpc n s 0 v).mp ((rows_memSpc _ _ _ hr v).mp h).2).2).2
  apply nodupFlatSpc _ _ (rows_nodupSpc _ _ _ hr)
  · intro x hx
    have nd : x.Nodup := (ord x hx).imp (by intro a b h; omega)
    exact nodupMapSpc _ (schedule_nodup _ _ _ nd) (by simp)
  · intro x hx y hy a u v
    obtain ⟨l,rfl,p⟩ := (shuffle_memSpc _ _).mp u
    obtain ⟨b,e,q⟩ := (shuffle_memSpc _ _).mp v
    cases e
    exact List.Perm.eq_of_pairwise (by intros; omega) (ord x hx) (ord y hy) (p.symm.trans q)
theorem count_startsSpc (n r s : Nat) (hr : 2 ≤ r) :
    (startsSpc n r s).length = factorial (r-1) * chooseSpc (n-r*s-1) (r-1) := by
  rw [startsSpc,flat_sizeSpc _ _ (factorial (r-1)),rows_countSpc _ _ _ hr,Nat.mul_comm]
  intro x h
  have e := ((rows_memSpc _ _ _ (by omega) x).mp h).1
  rw [shuffle_sizeSpc,show x.length=r-1 by omega]
theorem empty_startsSpc (n r s : Nat) (hr : 2 ≤ r) (e : n<r*(s+1)) :
    startsSpc n r s = [] := by
  rw [Nat.mul_add,Nat.mul_one] at e
  rw [← List.length_eq_zero_iff,count_startsSpc _ _ _ hr,
    chooseSpc_zero (show n-r*s-1 < r-1 by omega),Nat.mul_zero]
theorem split_resSpc (n s u v : Nat) (hs : s<n) (e : u+v=2*n+s) :
    u%n ≤ s ↔ u%n + v%n = s := by
  have q : (u%n + v%n)%n=s := by
    rw [← Nat.add_mod,e,Nat.mul_comm 2,Nat.mul_add_mod,Nat.mod_eq_of_lt hs]
  have a := Nat.mod_lt u (show 0<n by omega)
  have b := Nat.mod_lt v (show 0<n by omega)
  by_cases c : u%n + v%n < n
  · rw [Nat.mod_eq_of_lt c] at q; omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at q; omega
theorem flip_cutSpc (a u v : Block) (h : (u,v) ∈ cuts a) : (v,u) ∈ cuts a := by
  induction a generalizing u v with
  | nil => simp [cuts] at *; exact h.symm
  | cons x xs ih =>
    rw [cuts,List.mem_append,List.mem_map,List.mem_map] at h ⊢
    rcases h with ⟨⟨b,c⟩,p,k⟩|⟨⟨b,c⟩,p,k⟩
    · cases k
      exact Or.inr ⟨(c,b),ih _ _ p,rfl⟩
    · cases k
      exact Or.inl ⟨(c,b),ih _ _ p,rfl⟩
theorem unit_cutSpc (a : Block) :
    (cuts a).filter (fun p => p.2.isEmpty) = [(a,[])] := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [cuts,List.filter_map,Function.comp_def,ih]
theorem unit_partSpc (k : Nat) (a : Block) (h : a ≠ []) : [a] ∈ partitions (k+1) a := by
  cases a with
  | nil => contradiction
  | cons x xs =>
    have q : (xs,[]) ∈ (cuts xs).filter (fun p => p.2.isEmpty) := by rw [unit_cutSpc]; simp
    rw [partitions,List.mem_flatMap]
    refine ⟨(xs,[]),(List.mem_filter.mp q).1,List.mem_map.mpr ⟨[],?_,rfl⟩⟩
    cases k <;> simp [partitions]
theorem split_existsSpc (n s : Nat) (a : Block) (hs : s<n) (mass : a.sum=2*n+s) :
    splitSpc n s a ↔ ∃ bs ∈ partitions a.length a, bs.length=2 ∧ sigma bs (res n)=s := by
  cases a with
  | nil => simp at mass; omega
  | cons x xs =>
    rw [← partitions_stable (x::xs) (xs.length+2) (by simp),split_iffSpc]
    constructor
    · rintro ⟨u,v,p,eu,ev,c⟩
      have q := (split_data _ _ p).1
      have e := (split_resSpc n s u.sum v.sum hs (q.trans mass)).mp c
      have go (b d : Block) (m : (b,d) ∈ cuts xs) (ne : d ≠ [])
          (w : (x::b).sum%n + d.sum%n = s) :
          ∃ bs ∈ partitions (xs.length+2) (x::xs), bs.length=2 ∧ sigma bs (res n)=s := by
        refine ⟨[x::b,d],?_,rfl,?_⟩
        · rw [partitions,List.mem_flatMap]
          exact ⟨(b,d),m,List.mem_map.mpr ⟨[d],unit_partSpc _ d ne,rfl⟩⟩
        · simpa only [sigma,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
            Nat.add_zero,res] using w
      rw [cuts,List.mem_append,List.mem_map,List.mem_map] at p
      rcases p with ⟨⟨b,d⟩,m,k⟩|⟨⟨b,d⟩,m,k⟩
      · cases k
        exact go b d m ev e
      · cases k
        exact go d b (flip_cutSpc _ _ _ m) eu (by rw [Nat.add_comm]; exact e)
    · rintro ⟨bs,m,l,e⟩
      rw [partitions,List.mem_flatMap] at m
      obtain ⟨⟨b,d⟩,p,j⟩ := m
      obtain ⟨t,q,rfl⟩ := List.mem_map.mp j
      have ne : d ≠ [] := by
        rintro rfl
        simp only [partitions,List.mem_singleton] at q
        simp [q] at l
      refine ⟨x::b,d,?_,by simp,ne,?_⟩
      · rw [cuts,List.mem_append,List.mem_map]
        exact Or.inl ⟨(b,d),p,rfl⟩
      · change (x::b).sum%n + sigma t (res n) = s at e
        omega
theorem nosplit_filterSpc (n s : Nat) (a : Block) (hs : s<n)
    (mass : a.sum=2*n+s) (h : splitSpc n s a = false) :
    (partitions a.length a).filter (fun bs => sigma bs (res n) == s) = [[a]] := by
  cases a with
  | nil => simp at mass; omega
  | cons x xs =>
    let test := fun bs => sigma bs (res n) == s
    let F := fun (p : Block × Block) =>
      ((partitions xs.length p.2).map ((x::p.1) :: ·)).filter test
    have step (p : Block × Block) (hp : p ∈ cuts xs) :
        F p = if p.2.isEmpty then [[x::xs]] else [] := by
      rcases p with ⟨u,v⟩
      cases v with
      | nil =>
        have q : (u,[]) ∈ (cuts xs).filter (fun p => p.2.isEmpty) :=
          List.mem_filter.mpr ⟨hp,rfl⟩
        rw [unit_cutSpc,List.mem_singleton] at q
        have m : res n (x::xs)=s := by
          rw [res,mass,Nat.mul_comm 2,Nat.mul_add_mod,Nat.mod_eq_of_lt hs]
        have j : partitions xs.length [] = [[]] := by cases xs.length <;> rfl
        simp [F,test,(Prod.mk.inj q).1,j,sigma,m]
      | cons y ys =>
        change F (u,y::ys) = []
        apply List.filter_eq_nil_iff.mpr
        intro bs hb
        obtain ⟨t,_,rfl⟩ := List.mem_map.mp hb
        have k : ¬ res n (x::u) ≤ s := by
          intro c
          have g : splitSpc n s (x::xs) := by
            rw [split_iffSpc]
            refine ⟨x::u,y::ys,?_,by simp,by simp,c⟩
            rw [cuts,List.mem_append,List.mem_map]
            exact Or.inl ⟨(u,y::ys),hp,rfl⟩
          simp [h] at g
        change ¬ (res n (x::u) + sigma t (res n) == s) = true
        simp; omega
    have aux (l : List (Block × Block)) :
        (l.flatMap (fun p => if p.2.isEmpty then [[x::xs]] else [])) =
          (l.filter (fun p => p.2.isEmpty)).map (fun _ => [x::xs]) := by
      induction l with
      | nil => rfl
      | cons p l ih =>
        rw [List.flatMap_cons,List.filter_cons,ih]
        split <;> simp
    rw [List.length_cons,partitions,List.filter_flatMap]
    change (cuts xs).flatMap F = _
    rw [flat_eq _ F _ step,aux,unit_cutSpc]
    rfl
theorem nosplit_sumSpc (n s : Nat) (a : Block) (w : Block → Nat) (hs : s<n)
    (mass : a.sum=2*n+s) (h : splitSpc n s a = false) :
    sumPairs (partitions a.length a) (unscaled n w s) = (w a,0) := by
  have aux (l : List Blocks) :
      sumPairs l (unscaled n w s) =
        sumPairs (l.filter (fun bs => sigma bs (res n) == s)) (unscaled n w s) := by
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [pair_cons,List.filter_cons]
      by_cases e : sigma b (res n)=s
      · rw [beq_iff_eq.mpr e,ite_eq_left rfl,pair_cons,ih]
      · simp [e,unscaled,plusPair] at ih ⊢
        exact ih
  have m : res n a=s := by
    rw [res,mass,Nat.mul_comm 2,Nat.mul_add_mod,Nat.mod_eq_of_lt hs]
  rw [aux,nosplit_filterSpc n s a hs mass h]
  simp [sumPairs,unscaled,sigma,pairSum,m]
end Circle
namespace Circle
def ordProduct {α β γ : Type} (xs : List α) (ys : List β) (f : α → β → γ) :=
  xs.flatMap fun x => ys.map (f x)
theorem ordProduct_mem {α β γ : Type} (xs : List α) (ys : List β) (f : α → β → γ) (z : γ) :
    z ∈ ordProduct xs ys f ↔ ∃ x ∈ xs, ∃ y ∈ ys, f x y = z := by
  simp [ordProduct]
theorem ordFlat_size {α β : Type} (xs : List α) (f : α → List β) (m : Nat)
    (h : ∀ x ∈ xs, (f x).length = m) : (xs.flatMap f).length = xs.length*m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,h x (by simp),ih (fun y hy => h y (by simp [hy])),
      List.length_cons,Nat.succ_mul,Nat.add_comm]
theorem ordProduct_size {α β γ : Type} (xs : List α) (ys : List β) (f : α → β → γ) :
    (ordProduct xs ys f).length = xs.length * ys.length :=
  ordFlat_size xs _ _ (fun _ _ => List.length_map _)
theorem ordMap_unique {α β : Type} {xs : List α} (f : α → β) (h : xs.Nodup)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : (xs.map f).Nodup :=
  List.pairwise_map.mpr (h.imp_of_mem (fun {x y} hx hy ne e => ne (inj x hx y hy e)))
theorem ordProduct_unique {α β γ : Type} {xs : List α} {ys : List β}
    (f : α → β → γ) (hx : xs.Nodup) (hy : ys.Nodup)
    (inj : ∀ x ∈ xs, ∀ y ∈ ys, ∀ u ∈ xs, ∀ v ∈ ys, f x y = f u v → x = u ∧ y = v) :
    (ordProduct xs ys f).Nodup := by
  induction xs with
  | nil => simp [ordProduct]
  | cons x xs ih =>
    obtain ⟨p,q⟩ := List.nodup_cons.mp hx
    rw [ordProduct,List.flatMap_cons,List.nodup_append]
    refine ⟨ordMap_unique _ hy (fun y a v b e =>
      (inj x (by simp) y a x (by simp) v b e).2),
      ih q (fun u a y b v c t d => inj u (by simp [a]) y b v (by simp [c]) t d),?_⟩
    intro z hz r hr eq
    obtain ⟨y,a,rfl⟩ := List.mem_map.mp hz
    obtain ⟨u,b,v,c,rfl⟩ := (ordProduct_mem xs ys f r).mp hr
    exact p ((inj x (by simp) y a u (by simp [b]) v c eq).1.symm ▸ b)
def ordPerm (xs : Block) := schedules (fun _ => 0) xs (List.replicate xs.length 0)
theorem ordPerm_mem (xs ys : Block) : ys ∈ ordPerm xs ↔ ys.Perm xs := by
  rw [ordPerm,schedule_iff _ _ _ _ (by simp)]
  refine and_iff_left_of_imp (fun h => ?_)
  rw [← h.length_eq]
  clear h
  induction ys <;> simp_all [List.replicate_succ,allowedD]
theorem ordPerm_unique {xs : Block} (h : xs.Nodup) : (ordPerm xs).Nodup :=
  schedule_nodup _ _ _ h
theorem ordPerm_size (xs : Block) : (ordPerm xs).length = factorial xs.length := by
  suffices ∀ k, ∀ ys : Block, ys.length = k →
      (schedules (fun _ => 0) ys (List.replicate k 0)).length = factorial k from
    this _ xs rfl
  intro k
  induction k with
  | zero => intro ys _; rfl
  | succ k ih =>
    intro ys hy
    rw [List.replicate_succ,schedules,factorial]
    have e : readyD (fun _ => 0) ys 0 = ys := by simp [readyD]
    rw [e,ordFlat_size ys _ (factorial k) (by
      intro i hi
      rw [List.length_map,ih _ (by rw [List.length_erase_of_mem hi,hy]; simp)]),hy]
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
    gs = List.replicate k 0 ↔ gs.length = k ∧ gs.sum = 0 := by
  induction k generalizing gs with
  | zero => cases gs <;> simp
  | succ k ih =>
    cases gs with
    | nil => simp [List.replicate_succ]
    | cons g gs => simp [List.replicate_succ,ih,and_left_comm]
theorem ordAlloc_mem (k t : Nat) (gs : Block) :
    gs ∈ ordAlloc k t ↔ gs.length = k+1 ∧ gs.sum = t := by
  induction k generalizing t gs with
  | zero =>
    cases gs with
    | nil => simp [ordAlloc]
    | cons g gs =>
      cases gs <;> simp [ordAlloc]
  | succ k ih =>
    induction t generalizing gs with
    | zero => simp [ordAlloc,ordAlloc_zero]
    | succ t ht =>
      rw [ordAlloc,List.mem_append,List.mem_map,List.mem_map]
      constructor
      · rintro (⟨l,h,rfl⟩|⟨l,h,rfl⟩)
        · simp [(ih _ _).mp h]
        · obtain ⟨p,q⟩ := (ht _).mp h
          cases l with
          | nil => simp at p
          | cons g gs =>
            simp only [ordInc,List.length_cons,List.sum_cons] at *
            omega
      · rintro ⟨p,q⟩
        cases gs with
        | nil => simp at p
        | cons g gs =>
          simp only [List.length_cons,List.sum_cons] at p q
          cases g with
          | zero => exact Or.inl ⟨gs,(ih _ _).mpr ⟨by omega,by omega⟩,rfl⟩
          | succ g =>
            exact Or.inr ⟨g::gs,(ht _).mpr ⟨p,by simp only [List.sum_cons]; omega⟩,rfl⟩
theorem ordAlloc_unique (k t : Nat) : (ordAlloc k t).Nodup := by
  induction k generalizing t with
  | zero => simp [ordAlloc]
  | succ k ih =>
    induction t with
    | zero => simp [ordAlloc]
    | succ t ht =>
      rw [ordAlloc,List.nodup_append]
      refine ⟨ordMap_unique _ (ih _) (fun _ _ _ _ e => (List.cons.inj e).2),
        ordMap_unique _ ht ?_,?_⟩
      · intro x _ y _ e
        cases x <;> cases y <;> simp_all [ordInc]
      · intro x hx y hy e
        obtain ⟨l,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
        cases v <;> simp [ordInc] at e
theorem ordAlloc_size (k t : Nat) :
    (ordAlloc k t).length = ordChoose (t+k) k := by
  induction k generalizing t with
  | zero => simp [ordAlloc,ordChoose]
  | succ k ih =>
    induction t with
    | zero =>
      have upper (j i : Nat) (h : j<i) : ordChoose j i = 0 := by
        induction j generalizing i with
        | zero => cases i <;> simp_all [ordChoose]
        | succ j hj =>
          cases i with
          | zero => omega
          | succ i => rw [ordChoose,hj i (by omega),hj (i+1) (by omega)]
      have diag (j : Nat) : ordChoose j j = 1 := by
        induction j with
        | zero => rfl
        | succ j hj => rw [ordChoose,hj,upper _ _ (Nat.lt_succ_self j)]
      simp [ordAlloc,diag]
    | succ t ht =>
      rw [ordAlloc,List.length_append,List.length_map,List.length_map,ih,ht,
        show t+1+k=t+(k+1) by omega,show t+1+(k+1)=t+(k+1)+1 by omega,ordChoose]
theorem ordPerm_sum {xs ys : Block} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h <;> simp_all only [List.sum_cons] <;> omega
theorem ordSum_perm (a : Times) {xs ys : Block} (h : xs.Perm ys) :
    sigma xs a = sigma ys a := ordPerm_sum (h.map a)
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
    (ordMarch a ys gs y).map Prod.snd = gs := by
  induction ys generalizing gs y with
  | nil => cases gs <;> simp_all [ordMarch]
  | cons i ys ih =>
    cases gs with
    | nil => simp at h
    | cons g gs =>
      rw [ordMarch,List.map_cons,ih _ _ (Nat.succ.inj h)]
omit [NeZero n] in
theorem ordAdd_swap (x y z : Fin n) : x+y+z = x+z+y := by
  rw [assoc,comm y z,← assoc]
theorem ordAdd_cancel (x y z : Fin n) : x+z=y+z ↔ x=y := by
  rw [move,cancel]
theorem ordLinks_iff (a : Times) (ys : Block) (w : Walks n) (y z : Fin n) :
    ordLinks a ys w y z ↔
    ys.length = w.length ∧ w = ordMarch a ys (w.map Prod.snd) y ∧
      z + Fin.ofNat n (span w) = y + Fin.ofNat n (sigma ys a) := by
  induction ys generalizing w y with
  | nil =>
    cases w with
    | nil => simp [ordLinks,ordMarch,span,sigma,eq_comm]
    | cons p w => cases p; simp [ordLinks]
  | cons i ys ih =>
    cases w with
    | nil => simp [ordLinks]
    | cons p w =>
      obtain ⟨x,g⟩ := p
      simp only [ordLinks,ih,List.map_cons,ordMarch,List.length_cons,Nat.succ.injEq,
        List.cons.injEq,Prod.mk.injEq,and_true]
      have step (e : x + Fin.ofNat n g = y) :
          z + Fin.ofNat n (span ((x,g)::w)) = y + Fin.ofNat n (sigma (i::ys) a) ↔
          z + Fin.ofNat n (span w) = x + Fin.ofNat n (a i) + Fin.ofNat n (sigma ys a) := by
        change z + Fin.ofNat n (g + span w) = y + Fin.ofNat n (a i + sigma ys a) ↔ _
        rw [← e,add_natD,add_natD,ordAdd_swap z,ordAdd_swap x,
          ordAdd_swap (x + Fin.ofNat n (a i)),ordAdd_cancel]
      constructor
      · rintro ⟨e,l,b,c⟩
        have p := (move _ _ _).mp e
        exact ⟨l,⟨p,by rw [← p]; exact b⟩,(step e).mpr c⟩
      · rintro ⟨l,⟨p,b⟩,c⟩
        have e := (move _ _ _).mpr p
        exact ⟨e,l,by rw [p]; exact b,(step e).mp c⟩
theorem ordClose_iff (a : Times) (i : Nat) (ys : Block) (x : Fin n) (g : Nat) (w : Walks n) :
    ordLinks a ys w (x + Fin.ofNat n (a i)) (x + Fin.ofNat n g) ↔
    ys.length = w.length ∧ w = ordMarch a ys (w.map Prod.snd) (x + Fin.ofNat n (a i)) ∧
      span ((x,g)::w) % n = res n ((i::ys).map a) := by
  rw [ordLinks_iff,← add_natD,← add_natD,comm x (Fin.ofNat n (g + span w)),
    comm x (Fin.ofNat n (a i + sigma ys a)),ordAdd_cancel]
  change (_ ∧ _ ∧ Fin.ofNat n (g + span w) = Fin.ofNat n (a i + sigma ys a)) ↔ _
  rw [Fin.ext_iff]
  rfl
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
    (ordBuild a i ys (x,gs)).2.map Prod.snd = gs := by
  have l := ((ordPerm_mem _ _).mp h).length_eq
  have q := ((ordAlloc_mem _ _ _).mp u).1
  cases gs with
  | nil => simp at q
  | cons g gs =>
    change g :: (ordMarch a ys gs (x + Fin.ofNat n (a i))).map Prod.snd = g::gs
    rw [ordMarch_slack _ _ _ _ (l.trans (Nat.succ.inj q).symm)]
theorem ordCycles_unique (a : Times) (roots : List (Fin n)) (b : Block)
    (hr : roots.Nodup) (hb : b.Nodup) : (ordCycles a roots b).Nodup := by
  cases b with
  | nil => exact List.nodup_nil
  | cons i xs =>
    rw [ordCycles]
    refine ordProduct_unique _ (ordPerm_unique (List.nodup_cons.mp hb).2)
      (ordProduct_unique _ hr (ordAlloc_unique _ _) (fun _ _ _ _ _ _ _ _ e => Prod.mk.inj e)) ?_
    intro ys p r h zs q s k e
    obtain ⟨x,_,gs,hg,rfl⟩ := (ordProduct_mem _ _ _ _).mp h
    obtain ⟨y,_,ls,hl,rfl⟩ := (ordProduct_mem _ _ _ _).mp k
    have u := congrArg (fun v : OrdCycle n => v.2.map Prod.snd) e
    change (ordBuild a i ys (x,gs)).2.map Prod.snd = (ordBuild a i zs (y,ls)).2.map Prod.snd at u
    rw [ordBuild_data _ _ _ _ _ _ _ p hg,ordBuild_data _ _ _ _ _ _ _ q hl] at u
    simp only [ordBuild,Prod.mk.injEq,List.cons.injEq] at e
    exact ⟨e.1.2,Prod.ext e.2.1.1 u⟩
theorem ordCycles_size (a : Times) (roots : List (Fin n)) (b : Block) (hb : b ≠ []) :
    (ordCycles a roots b).length = roots.length * ordWeight n (b.map a) := by
  cases b with
  | nil => contradiction
  | cons i xs =>
    rw [ordCycles,ordProduct_size,ordProduct_size,ordPerm_size,ordAlloc_size,ordWeight,
      List.length_map,List.length_cons,Nat.succ_sub_one]
    ac_rfl
theorem ordCycles_iff (a : Times) (roots : List (Fin n)) (b : Block) (c : OrdCycle n) :
    c ∈ ordCycles a roots b ↔ ordValid a roots b c ∧ span c.2 < n := by
  cases b with
  | nil =>
    obtain ⟨ys,w⟩ := c
    simp [ordCycles,ordValid]
  | cons i xs =>
    rw [ordCycles,ordProduct_mem]
    constructor
    · rintro ⟨ys,p,r,h,rfl⟩
      obtain ⟨x,hx,gs,hg,rfl⟩ := (ordProduct_mem _ _ _ _).mp h
      have eq := ordBuild_data a i _ _ _ x _ p hg
      have q := (ordPerm_mem _ _).mp p
      obtain ⟨l,s⟩ := (ordAlloc_mem _ _ _).mp hg
      have m : span (ordBuild a i ys (x,gs)).2 = res n ((i::xs).map a) := by
        rw [span,eq,s]
      have small : span (ordBuild a i ys (x,gs)).2 < n := by
        rw [m]
        exact Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))
      refine ⟨?_,small⟩
      cases gs with
      | nil => simp at l
      | cons g gs =>
        let w := ordMarch a ys gs (x + Fin.ofNat n (a i))
        change ordValid _ _ _ (i::ys,(x,g)::w)
        rw [ordValid,ordClose_iff]
        have z : w.map Prod.snd = gs := (List.cons.inj eq).2
        have zl := congrArg List.length z
        rw [List.length_map] at zl
        refine ⟨rfl,q,hx,by rw [q.length_eq,zl,Nat.succ.inj l],by rw [z],?_⟩
        change span (ordBuild a i ys (x,g::gs)).2 % n = _
        rw [Nat.mod_eq_of_lt small,m,res,res,ordPerm_sum ((q.cons i).map a)]
    · rintro ⟨v,small⟩
      obtain ⟨ys,w⟩ := c
      cases ys with
      | nil => simp [ordValid] at v
      | cons j ys =>
        cases w with
        | nil => simp [ordValid] at v
        | cons p w =>
          obtain ⟨x,g⟩ := p
          rw [ordValid,ordClose_iff] at v
          obtain ⟨rfl,q,hx,l,e,s⟩ := v
          rw [Nat.mod_eq_of_lt small,res,ordPerm_sum ((q.cons j).map a)] at s
          refine ⟨ys,(ordPerm_mem _ _).mpr q,(x,g::w.map Prod.snd),
            (ordProduct_mem _ _ _ _).mpr ⟨x,hx,_,(ordAlloc_mem _ _ _).mpr ⟨?_,s⟩,rfl⟩,?_⟩
          · simp [← l,q.length_eq]
          · change (j::ys,(x,g)::ordMarch a ys (w.map Prod.snd) (x + Fin.ofNat n (a j))) = _
            rw [← e]
theorem ordCycles_span (a : Times) (roots : List (Fin n)) (b : Block) (c : OrdCycle n)
    (h : c ∈ ordCycles a roots b) : span c.2 = res n (b.map a) := by
  cases b with
  | nil => simp [ordCycles] at h
  | cons i xs =>
    rw [ordCycles] at h
    obtain ⟨ys,p,r,j,rfl⟩ := (ordProduct_mem _ _ _ _).mp h
    obtain ⟨x,_,gs,hg,rfl⟩ := (ordProduct_mem _ _ _ _).mp j
    rw [span,ordBuild_data _ _ _ _ _ _ _ p hg]
    exact ((ordAlloc_mem _ _ _).mp hg).2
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
    ordAll a roots bs cs ∧ ordAmount cs = sigma (bs.map (List.map a)) (res n) := by
  induction bs generalizing roots cs with
  | nil =>
    simp [ordSets] at h
    subst cs
    exact ⟨trivial,rfl⟩
  | cons b bs ih =>
    rw [ordSets] at h
    obtain ⟨c,p,ds,q,rfl⟩ := (ordProduct_mem _ _ _ _).mp h
    obtain ⟨v,t⟩ := ih _ _ q
    refine ⟨⟨((ordCycles_iff _ _ _ _).mp p).1,v⟩,?_⟩
    change span c.2 + ordAmount ds = res n (b.map a) + sigma (bs.map (List.map a)) (res n)
    rw [ordCycles_span _ _ _ _ p,t]
theorem ordSets_complete (a : Times) (roots : List (Fin n)) (bs : Blocks) (cs : List (OrdCycle n))
    (h : ordAll a roots bs cs) (small : ordAmount cs < n) : cs ∈ ordSets a roots bs := by
  induction bs generalizing roots cs with
  | nil => cases cs <;> simp_all [ordAll,ordSets]
  | cons b bs ih =>
    cases cs with
    | nil => simp [ordAll] at h
    | cons c cs =>
      rw [ordAll] at h
      change span c.2 + ordAmount cs < n at small
      rw [ordSets,ordProduct_mem]
      exact ⟨c,(ordCycles_iff _ _ _ _).mpr ⟨h.1,by omega⟩,cs,ih _ _ h.2 (by omega),rfl⟩
theorem ordSolutions_iff (a : Times) (bs : Blocks) (s : Nat) (hs : s<n) (cs : List (OrdCycle n)) :
    cs ∈ ordSolutions n a bs s ↔ ordAll a [0] bs cs ∧ ordAmount cs = s := by
  constructor
  · intro h
    unfold ordSolutions at h
    split at h
    · rename_i e
      rw [← e]
      exact ordSets_sound _ _ _ _ h
    · contradiction
  · rintro ⟨p,q⟩
    have h := ordSets_complete _ _ _ _ p (by omega)
    have e := (ordSets_sound _ _ _ _ h).2
    rw [ordSolutions,ite_eq_left (e.symm.trans q)]
    exact h
theorem ordSets_unique (a : Times) (roots : List (Fin n)) (bs : Blocks)
    (hr : roots.Nodup) (hb : bs.flatten.Nodup) : (ordSets a roots bs).Nodup := by
  induction bs generalizing roots with
  | nil => simp [ordSets]
  | cons b bs ih =>
    rw [List.flatten_cons,List.nodup_append] at hb
    rw [ordSets]
    exact ordProduct_unique _ (ordCycles_unique _ _ _ hr hb.1)
      (ih _ (List.nodup_finRange n) hb.2.1) (fun _ _ _ _ _ _ _ _ e => List.cons.inj e)
theorem ordSolutions_unique (a : Times) (bs : Blocks) (s : Nat) (hb : bs.flatten.Nodup) :
    (ordSolutions n a bs s).Nodup := by
  unfold ordSolutions
  split
  · exact ordSets_unique _ _ _ (by simp) hb
  · exact List.nodup_nil
theorem ordSets_size (a : Times) (bs : Blocks) (hb : ∀ b ∈ bs, b ≠ []) :
    (ordSets a (List.finRange n) bs).length = blockMass n (ordWeight n) (bs.map (List.map a)) := by
  induction bs with
  | nil => simp [ordSets,blockMass]
  | cons b bs ih =>
    rw [ordSets,ordProduct_size,ordCycles_size _ _ _ (hb b (by simp)),
      ih (fun u h => hb u (by simp [h])),List.length_finRange]
    simp only [blockMass,List.map_cons,List.prod_cons,List.length_cons,Nat.pow_succ]
    ac_rfl
theorem ordSolutions_size (a : Times) (bs : Blocks) (s : Nat) (p : bs ≠ [])
    (hb : ∀ b ∈ bs, b ≠ []) :
    (ordSolutions n a bs s).length =
      (unscaled n (ordWeight n) s (bs.map (List.map a))).1 := by
  unfold ordSolutions unscaled
  split
  · cases bs with
    | nil => contradiction
    | cons b bs =>
      rw [ordSets,ordProduct_size,ordCycles_size _ _ _ (hb b (by simp)),
        ordSets_size _ _ (fun u h => hb u (by simp [h]))]
      simp only [blockMass,List.map_cons,List.prod_cons,List.length_cons,Nat.succ_sub_one,
        List.length_nil,Nat.zero_add,Nat.one_mul]
      ac_rfl
  · rfl
theorem ordCuts_map (a : Times) (xs : Block) :
    (cuts xs).map (fun p => (p.1.map a,p.2.map a)) = cuts (xs.map a) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.map_cons,cuts,cuts,← ih]
    simp only [List.map_append,List.map_map,Function.comp_def,List.map_cons]
theorem ordParts_map (a : Times) (k : Nat) (xs : Block) :
    (partitions k xs).map (List.map (List.map a)) = partitions k (xs.map a) := by
  induction k generalizing xs with
  | zero => cases xs <;> rfl
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons i xs =>
      rw [List.map_cons,partitions,partitions,← ordCuts_map,List.map_flatMap,List.flatMap_map]
      apply flat_eq
      intro p _
      simp only [Function.comp_def,← ih,List.map_map,List.map_cons]
theorem ordCuts_perm (xs : Block) (p : Block × Block) (h : p ∈ cuts xs) :
    (p.1 ++ p.2).Perm xs := by
  induction xs generalizing p with
  | nil => simp [cuts] at h; subst p; exact List.Perm.refl _
  | cons i xs ih =>
    simp only [cuts,List.mem_append,List.mem_map] at h
    rcases h with ⟨q,h,rfl⟩|⟨q,h,rfl⟩
    · exact (ih q h).cons i
    · exact (List.perm_middle).trans ((ih q h).cons i)
theorem ordParts_shape (k : Nat) (xs : Block) (bs : Blocks) (h : bs ∈ partitions k xs) :
    bs.flatten.Perm xs ∧ ∀ b ∈ bs, b ≠ [] := by
  induction k generalizing xs bs with
  | zero =>
    cases xs with
    | nil => simp [partitions] at h; subst bs; simp
    | cons => simp [partitions] at h
  | succ k ih =>
    cases xs with
    | nil => simp [partitions] at h; subst bs; simp
    | cons i xs =>
      simp only [partitions,List.mem_flatMap,List.mem_map] at h
      obtain ⟨p,h,ys,q,rfl⟩ := h
      obtain ⟨r,v⟩ := ih _ _ q
      refine ⟨(((List.Perm.refl p.1).append r).trans (ordCuts_perm _ _ h)).cons i,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|h'
      · simp
      · exact v _ h'
def ordMatches (n : Nat) [NeZero n] (a : Times) (xs : Block) (s : Nat) :=
  (partitions xs.length xs).flatMap fun bs => ordSolutions n a bs s
theorem ordMatches_iff (a : Times) (xs : Block) (s : Nat) (hs : s<n) (cs : List (OrdCycle n)) :
    cs ∈ ordMatches n a xs s ↔
      ∃ bs ∈ partitions xs.length xs, ordAll a [0] bs cs ∧ ordAmount cs = s := by
  simp only [ordMatches,List.mem_flatMap,ordSolutions_iff a _ s hs]
theorem ordMatches_size (a : Times) (xs : Block) (s : Nat) (hne : xs ≠ []) :
    (ordMatches n a xs s).length =
      (sumPairs (partitions (xs.map a).length (xs.map a))
        (unscaled n (ordWeight n) s)).1 := by
  rw [ordMatches,List.length_flatMap,List.length_map,← ordParts_map]
  simp only [sumPairs,sigma,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro bs h
  obtain ⟨p,r⟩ := ordParts_shape _ _ _ h
  apply ordSolutions_size _ _ _ _ r
  intro e
  subst bs
  exact hne (List.length_eq_zero_iff.mp p.length_eq.symm)
theorem ordFlat_unique {α β : Type} (xs : List α) (f : α → List β) (h : xs.Nodup)
    (u : ∀ x ∈ xs, (f x).Nodup)
    (v : ∀ x ∈ xs, ∀ y ∈ xs, ∀ z ∈ f x, z ∈ f y → x=y) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨g,q⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨u x (by simp),ih q (fun y hy => u y (by simp [hy]))
      (fun y hy w hw => v y (by simp [hy]) w (by simp [hw])),?_⟩
    intro z hz t ht e
    subst t
    obtain ⟨y,hy,m⟩ := List.mem_flatMap.mp ht
    exact g ((v x (by simp) y (by simp [hy]) z hz m).symm ▸ hy)
theorem ordCuts_avoid (xs : Block) (i : Nat) (h : i ∉ xs) (p : Block × Block)
    (m : p ∈ cuts xs) : i ∉ p.1 := by
  intro bad
  exact h ((ordCuts_perm xs p m).mem_iff.mp (List.mem_append_left _ bad))
theorem ordCuts_unique (xs : Block) (h : xs.Nodup) : (cuts xs).Nodup := by
  induction xs with
  | nil => simp [cuts]
  | cons i xs ih =>
    obtain ⟨g,q⟩ := List.nodup_cons.mp h
    rw [cuts,List.nodup_append]
    refine ⟨ordMap_unique _ (ih q) ?_,ordMap_unique _ (ih q) ?_,?_⟩
    · intro x _ y _ e
      exact Prod.ext (List.cons.inj (Prod.mk.inj e).1).2 (Prod.mk.inj e).2
    · intro x _ y _ e
      exact Prod.ext (Prod.mk.inj e).1 (List.cons.inj (Prod.mk.inj e).2).2
    · intro x hx y hy e
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hy
      apply ordCuts_avoid xs i g r hr
      rw [← (Prod.mk.inj e).1]
      simp
theorem ordCuts_same (xs : Block) (h : xs.Nodup) (p q : Block × Block)
    (u : p ∈ cuts xs) (v : q ∈ cuts xs) (e : p.1.Perm q.1) : p=q := by
  induction xs generalizing p q with
  | nil => simp [cuts] at u v; exact u.trans v.symm
  | cons i xs ih =>
    obtain ⟨g,r⟩ := List.nodup_cons.mp h
    simp only [cuts,List.mem_append,List.mem_map] at u v
    rcases u with ⟨p,u,rfl⟩|⟨p,u,rfl⟩ <;> rcases v with ⟨q,v,rfl⟩|⟨q,v,rfl⟩
    · rw [ih r p q u v e.cons_inv]
    · exact False.elim (ordCuts_avoid xs i g q v (e.mem_iff.mp (by simp)))
    · exact False.elim (ordCuts_avoid xs i g p u (e.mem_iff.mpr (by simp)))
    · rw [ih r p q u v e]
theorem ordParts_unique (k : Nat) (xs : Block) (h : xs.Nodup) :
    (partitions k xs).Nodup := by
  induction k generalizing xs with
  | zero => cases xs <;> simp [partitions]
  | succ k ih =>
    cases xs with
    | nil => simp [partitions]
    | cons i xs =>
      have d := (List.nodup_cons.mp h).2
      rw [partitions]
      apply ordFlat_unique _ _ (ordCuts_unique _ d)
      · intro p u
        have r := (List.nodup_append.mp ((ordCuts_perm _ _ u).symm.nodup d)).2.1
        exact ordMap_unique _ (ih _ r) (fun _ _ _ _ e => (List.cons.inj e).2)
      · intro p u q v z hz hq
        obtain ⟨ys,_,rfl⟩ := List.mem_map.mp hz
        obtain ⟨zs,_,e⟩ := List.mem_map.mp hq
        exact ordCuts_same _ d p q u v
          (List.Perm.of_eq (List.cons.inj (List.cons.inj e).1).2.symm)
theorem ordParts_same (a : Times) (roots : List (Fin n)) (k : Nat) (xs : Block) (h : xs.Nodup)
    (bs ds : Blocks) (u : bs ∈ partitions k xs) (v : ds ∈ partitions k xs)
    (cs : List (OrdCycle n)) (b : ordAll a roots bs cs) (d : ordAll a roots ds cs) :
    bs = ds := by
  induction k generalizing xs roots bs ds cs with
  | zero =>
    cases xs with
    | nil => simp [partitions] at u v; exact u.trans v.symm
    | cons => simp [partitions] at u
  | succ k ih =>
    cases xs with
    | nil => simp [partitions] at u v; exact u.trans v.symm
    | cons i xs =>
      have r := (List.nodup_cons.mp h).2
      simp only [partitions,List.mem_flatMap,List.mem_map] at u v
      obtain ⟨p,u,ys,j,rfl⟩ := u
      obtain ⟨q,v,zs,l,rfl⟩ := v
      cases cs with
      | nil => simp [ordAll] at b
      | cons c cs =>
        rw [ordAll] at b d
        have eq : p.1.Perm q.1 := by
          obtain ⟨labels,w⟩ := c
          cases labels with
          | nil => simp [ordValid] at b
          | cons t ts =>
            cases w with
            | nil => simp [ordValid] at b
            | cons z w =>
              obtain ⟨x,g⟩ := z
              rw [ordValid] at b d
              exact b.1.2.1.symm.trans d.1.2.1
        have e := ordCuts_same _ r _ _ u v eq
        subst q
        have nd := (List.nodup_append.mp ((ordCuts_perm _ _ u).symm.nodup r)).2.1
        rw [ih _ _ nd _ _ j l _ b.2 d.2]
theorem ordMatches_unique (a : Times) (xs : Block) (s : Nat) (h : xs.Nodup) (hs : s < n) :
    (ordMatches n a xs s).Nodup := by
  apply ordFlat_unique _ _ (ordParts_unique _ _ h)
  · intro bs u
    exact ordSolutions_unique _ _ _ ((ordParts_shape _ _ _ u).1.symm.nodup h)
  · intro bs u ds v cs b d
    exact ordParts_same _ _ _ _ h _ _ u v cs
      ((ordSolutions_iff _ _ _ hs _).mp b).1 ((ordSolutions_iff _ _ _ hs _).mp d).1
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
theorem ordRotate_perm (xs : Block) : (ordRotate xs).Perm xs := by
  cases xs with
  | nil => exact List.Perm.refl _
  | cons i ys => exact List.perm_append_singleton _ _
theorem ordCuts_reorder (xs ys zs : Block) (h : xs.Perm (ys++zs)) :
    ∃ p ∈ cuts xs, p.1.Perm ys ∧ p.2.Perm zs := by
  induction xs generalizing ys zs with
  | nil =>
    have l := h.length_eq
    rw [List.length_nil,List.length_append] at l
    have y := List.length_eq_zero_iff.mp (show ys.length=0 by omega)
    have z := List.length_eq_zero_iff.mp (show zs.length=0 by omega)
    subst ys zs
    exact ⟨([],[]),by simp [cuts],List.Perm.refl _,List.Perm.refl _⟩
  | cons i xs ih =>
    have m := h.mem_iff.mp (show i ∈ i::xs by simp)
    rw [cuts]
    rcases List.mem_append.mp m with e|e
    · have p := List.perm_cons_erase e
      have u := (h.trans (p.append (List.Perm.refl zs))).cons_inv
      obtain ⟨q,t,r,v⟩ := ih _ _ u
      exact ⟨(i::q.1,q.2),List.mem_append_left _ (List.mem_map.mpr ⟨q,t,rfl⟩),
        (r.cons i).trans p.symm,v⟩
    · have p := List.perm_cons_erase e
      have u := ((h.trans ((List.Perm.refl ys).append p)).trans List.perm_middle).cons_inv
      obtain ⟨q,t,r,v⟩ := ih _ _ u
      exact ⟨(q.1,i::q.2),List.mem_append_right _ (List.mem_map.mpr ⟨q,t,rfl⟩),
        r,(v.cons i).trans p.symm⟩
theorem ordExtract (f : Times) (i z : Nat) (xs : Block) (h : ((i::xs).map f).Perm (z::xs)) :
    ∃ ys vs, xs.Perm (ys++vs) ∧ (i::ys).map f = ys++[z] ∧ (vs.map f).Perm vs := by
  suffices ∀ k, ∀ j : Nat, ∀ l : Block, l.length ≤ k → ((j::l).map f).Perm (z::l) →
      ∃ ys vs, l.Perm (ys++vs) ∧ (j::ys).map f = ys++[z] ∧ (vs.map f).Perm vs from
    this _ i xs (Nat.le_refl _) h
  intro k
  induction k with
  | zero =>
    intro j l hl e
    have empty := List.length_eq_zero_iff.mp (show l.length=0 by omega)
    subst l
    have p := e.mem_iff.mp (show f j ∈ (j::[]).map f by simp)
    simp at p
    exact ⟨[],[],List.Perm.refl _,by simp [p],List.Perm.refl _⟩
  | succ k ih =>
    intro j l hl e
    rw [List.map_cons] at e
    by_cases p : f j=z
    · rw [p] at e
      exact ⟨[],l,List.Perm.refl _,by simp [p],e.cons_inv⟩
    · have m := (List.mem_cons.mp (e.mem_iff.mp (by simp : f j ∈ f j::l.map f))).resolve_left p
      have q := List.perm_cons_erase m
      have d := ((e.trans (q.cons z)).trans (List.Perm.swap _ _ _)).cons_inv
      have r := (q.map f).symm.trans d
      obtain ⟨ys,vs,g,t,b⟩ := ih (f j) (l.erase (f j))
        (by rw [List.length_erase_of_mem m]; omega) r
      exact ⟨f j::ys,vs,q.trans (g.cons _),by rw [List.map_cons,t]; rfl,b⟩
theorem ordPath_unique (f : Times) (i z : Nat) (ys zs : Block)
    (p : (i::ys).map f = ys++[z]) (q : (i::zs).map f = zs++[z])
    (u : z ∉ ys) (v : z ∉ zs) : ys=zs := by
  induction ys generalizing i zs with
  | nil =>
    cases zs with
    | nil => rfl
    | cons j zs =>
      have e := (List.cons.inj p).1.symm.trans (List.cons.inj q).1
      exact False.elim (v (List.mem_cons.mpr (.inl e)))
  | cons j ys ih =>
    cases zs with
    | nil =>
      have e := (List.cons.inj q).1.symm.trans (List.cons.inj p).1
      exact False.elim (u (List.mem_cons.mpr (.inl e)))
    | cons l zs =>
      have e := (List.cons.inj p).1.symm.trans (List.cons.inj q).1
      subst l
      rw [ih j zs (List.cons.inj p).2 (List.cons.inj q).2
        (fun h => u (List.mem_cons.mpr (.inr h))) (fun h => v (List.mem_cons.mpr (.inr h)))]
theorem ordAt_iff (a : Times) (f : Times) (w : Nat → Fin n × Nat) (i z : Nat) (ys : Block)
    (p : (i::ys).map f = ys++[z]) :
    (∀ j ∈ i::ys, ordAt a f w j) ↔
      ordLinks a ys (ys.map w) ((w i).1 + Fin.ofNat n (a i))
        ((w z).1 + Fin.ofNat n (w z).2) := by
  induction ys generalizing i with
  | nil =>
    have e : f i = z := (List.cons.inj p).1
    simp [ordAt,e,ordLinks]
  | cons j ys ih =>
    have e : f i=j := (List.cons.inj p).1
    rw [List.forall_mem_cons,ih j (List.cons.inj p).2,List.map_cons,
      show w j=((w j).1,(w j).2) from rfl,ordLinks,ordAt,e,eq_comm]
theorem ordEncode (a : Times) (f : Times) (w : Nat → Fin n × Nat) (k : Nat)
    (xs : Block) (roots : List (Fin n)) (b : xs.length ≤ k) (h : (xs.map f).Perm xs)
    (r : ordRoot roots w xs) (e : ∀ i ∈ xs, ordAt a f w i) :
    ∃ bs ∈ partitions k xs, ∃ cs, ordAll a roots bs cs ∧ ordReads f w cs := by
  induction k generalizing xs roots with
  | zero =>
    have empty := List.length_eq_zero_iff.mp (show xs.length=0 by omega)
    subst xs
    exact ⟨[],by simp [partitions],[],trivial,by simp [ordReads]⟩
  | succ k ih =>
    cases xs with
    | nil => exact ⟨[],by simp [partitions],[],trivial,by simp [ordReads]⟩
    | cons i xs =>
      obtain ⟨ys,vs,p,q,t⟩ := ordExtract f i i xs h
      obtain ⟨l,m,u,v⟩ := ordCuts_reorder _ _ _ p
      have g := (v.map f).trans (t.trans v.symm)
      have c := ordCuts_perm _ _ m
      have remain (j) (hj : j∈l.2) : ordAt a f w j :=
        e j (List.mem_cons.mpr (.inr (c.mem_iff.mp (List.mem_append_right _ hj))))
      have root : ordRoot (List.finRange n) w l.2 := by
        cases l.2 with
        | nil => trivial
        | cons j js => exact List.mem_finRange _
      have small : l.2.length ≤ k := by
        have d := (split_data xs l m).2
        rw [List.length_cons] at b
        omega
      obtain ⟨bs,y,cs,z,d⟩ := ih _ _ small g root remain
      let block := (i::ys,(i::ys).map w)
      refine ⟨(i::l.1)::bs,?_,block::cs,⟨?_,z⟩,?_⟩
      · rw [partitions,List.mem_flatMap]
        exact ⟨l,m,List.mem_map.mpr ⟨bs,y,rfl⟩⟩
      · change ordValid a roots (i::l.1) (i::ys,((w i).1,(w i).2)::ys.map w)
        rw [ordValid]
        refine ⟨rfl,u.symm,r,(ordAt_iff a f w i i ys q).mp ?_⟩
        intro j hj
        apply e j
        rcases List.mem_cons.mp hj with h'|h'
        · exact List.mem_cons.mpr (.inl h')
        · exact List.mem_cons.mpr (.inr (p.mem_iff.mpr (List.mem_append_left _ h')))
      · intro c hc
        rcases List.mem_cons.mp hc with rfl|h'
        · exact ⟨q,rfl⟩
        · exact d _ h'
theorem ordDecode (a : Times) (f : Times) (w : Nat → Fin n × Nat) (k : Nat)
    (xs : Block) (roots : List (Fin n)) (bs : Blocks) (cs : List (OrdCycle n))
    (p : bs ∈ partitions k xs) (h : ordAll a roots bs cs) (d : ordReads f w cs) :
    (xs.map f).Perm xs ∧ sigma xs (fun i => (w i).2) = ordAmount cs ∧
      ordRoot roots w xs ∧ ∀ i ∈ xs, ordAt a f w i := by
  induction k generalizing xs roots bs cs with
  | zero =>
    cases xs with
    | nil =>
      simp [partitions] at p
      subst bs
      cases cs <;> simp_all [ordAll,ordRoot,sigma,ordAmount]
    | cons => simp [partitions] at p
  | succ k ih =>
    cases xs with
    | nil =>
      simp [partitions] at p
      subst bs
      cases cs <;> simp_all [ordAll,ordRoot,sigma,ordAmount]
    | cons i xs =>
      simp only [partitions,List.mem_flatMap,List.mem_map] at p
      obtain ⟨l,m,ys,q,rfl⟩ := p
      cases cs with
      | nil => simp [ordAll] at h
      | cons c cs =>
        rw [ordAll] at h
        obtain ⟨t,g,_,s⟩ := ih _ _ _ _ q h.2 (fun z hz => d z (List.mem_cons.mpr (.inr hz)))
        obtain ⟨ef,ew⟩ := d c (by simp)
        have j := h.1
        obtain ⟨labels,v⟩ := c
        change v = labels.map w at ew
        subst v
        cases labels with
        | nil => simp [ordValid] at j
        | cons u us =>
          change ordValid a roots (i::l.1) (u::us,((w u).1,(w u).2)::us.map w) at j
          rw [ordValid] at j
          obtain ⟨rfl,b,r,link⟩ := j
          have e := (ordAt_iff _ f _ u u _ ef).mpr link
          have perm : ((u::us) ++ l.2).Perm (u::xs) :=
            ((b.append (List.Perm.refl l.2)).trans (ordCuts_perm _ _ m)).cons u
          refine ⟨?_,?_,r,?_⟩
          · apply (perm.symm.map f).trans
            rw [List.map_append]
            have cyc : ((u::us).map f).Perm (u::us) :=
              (List.Perm.of_eq ef).trans (ordRotate_perm _)
            exact (cyc.append t).trans perm
          · rw [ordSum_perm _ perm.symm]
            change _ = span ((u::us).map w) + ordAmount cs
            simp only [sigma,List.map_append,List.sum_append,span,List.map_map,Function.comp_def] at *
            rw [g]
          · intro j hj
            rcases List.mem_append.mp (perm.mem_iff.mpr hj) with m'|m'
            · exact e _ m'
            · exact s _ m'
theorem ordLabelled_iff (a : Times) (xs : Block) (s : Nat) (hs : s<n)
    (f : Times) (w : Nat → Fin n × Nat) :
    ordLabelled a xs s f w ↔ ∃ cs ∈ ordMatches n a xs s, ordReads f w cs := by
  constructor
  · rintro ⟨p,q,r,e⟩
    obtain ⟨bs,h,cs,b,d⟩ := ordEncode a f w xs.length xs _ (Nat.le_refl _) p r e
    have u := (ordDecode _ _ _ _ _ _ _ _ h b d).2.1
    exact ⟨cs,(ordMatches_iff _ _ _ hs _).mpr ⟨bs,h,b,u.symm.trans q⟩,d⟩
  · rintro ⟨cs,h,d⟩
    obtain ⟨bs,p,b,e⟩ := (ordMatches_iff _ _ _ hs _).mp h
    obtain ⟨u,v,r,t⟩ := ordDecode _ _ _ _ _ _ _ _ p b d
    exact ⟨u,v.trans e,r,t⟩
theorem ordRepresent {α : Type} [Inhabited α] (xs : Block) (ys : List α)
    (h : xs.Nodup) (l : xs.length=ys.length) :
    ∃ f : Nat → α, xs.map f = ys := by
  induction xs generalizing ys with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp l.symm
    exact ⟨fun _ => default,rfl⟩
  | cons i xs ih =>
    cases ys with
    | nil => simp at l
    | cons y ys =>
      obtain ⟨m,d⟩ := List.nodup_cons.mp h
      obtain ⟨f,e⟩ := ih ys d (Nat.succ.inj l)
      let g := fun j => if j=i then y else f j
      have eq : xs.map g = xs.map f := by
        apply List.map_congr_left
        intro j hj
        have n : j≠i := fun z => m (z ▸ hj)
        simp [g,n]
      exact ⟨g,by rw [List.map_cons,eq,e]; simp [g]⟩
theorem ordRepresent_all {α β : Type} [Inhabited β] (cs : List α)
    (x : α → Block) (y : α → List β) (h : (cs.flatMap x).Nodup)
    (l : ∀ c ∈ cs, (x c).length = (y c).length) :
    ∃ f : Nat → β, ∀ c ∈ cs, (x c).map f = y c := by
  have eq : (cs.flatMap x).length=(cs.flatMap y).length := by
    rw [List.length_flatMap,List.length_flatMap,List.map_congr_left l]
  obtain ⟨f,t⟩ := ordRepresent _ _ h eq
  refine ⟨f,?_⟩
  clear eq h
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.map_append] at t
    obtain ⟨u,v⟩ := List.append_inj t (by rw [List.length_map]; exact l _ (by simp))
    rw [List.forall_mem_cons]
    exact ⟨u,ih (fun z hz => l z (by simp [hz])) v⟩
theorem ordValid_shape (a : Times) (roots : List (Fin n)) (b : Block) (c : OrdCycle n)
    (h : ordValid a roots b c) : c.1.Perm b ∧ c.1.length = c.2.length := by
  cases b with
  | nil => simp [ordValid] at h
  | cons i xs =>
    obtain ⟨ys,w⟩ := c
    cases ys with
    | nil => simp [ordValid] at h
    | cons j ys =>
      cases w with
      | nil => simp [ordValid] at h
      | cons p w =>
        obtain ⟨x,g⟩ := p
        rw [ordValid,ordLinks_iff] at h
        obtain ⟨rfl,t,_,l,_⟩ := h
        exact ⟨t.cons _,congrArg Nat.succ l⟩
theorem ordAll_shape (a : Times) (roots : List (Fin n)) (bs : Blocks) (cs : List (OrdCycle n))
    (h : ordAll a roots bs cs) :
    (cs.flatMap Prod.fst).Perm bs.flatten ∧ ∀ c ∈ cs, c.1.length = c.2.length := by
  induction bs generalizing roots cs with
  | nil => cases cs <;> simp_all [ordAll]
  | cons b bs ih =>
    cases cs with
    | nil => simp [ordAll] at h
    | cons c cs =>
      rw [ordAll] at h
      obtain ⟨p,q⟩ := ih _ _ h.2
      obtain ⟨u,v⟩ := ordValid_shape _ _ _ _ h.1
      exact ⟨u.append p,List.forall_mem_cons.mpr ⟨v,q⟩⟩
theorem ordMatches_shape (a : Times) (xs : Block) (s : Nat) (hs : s<n)
    (cs : List (OrdCycle n)) (m : cs ∈ ordMatches n a xs s) :
    (cs.flatMap Prod.fst).Perm xs ∧ ∀ c ∈ cs, c.1.length = c.2.length := by
  obtain ⟨bs,p,h,_⟩ := (ordMatches_iff _ _ _ hs _).mp m
  obtain ⟨v,l⟩ := ordAll_shape _ _ _ _ h
  exact ⟨v.trans (ordParts_shape _ _ _ p).1,l⟩
theorem ordReads_exists (a : Times) (xs : Block) (s : Nat) (hs : s<n) (d : xs.Nodup)
    (cs : List (OrdCycle n)) (m : cs ∈ ordMatches n a xs s) :
    ∃ f w, ordLabelled a xs s f w ∧ ordReads f w cs := by
  obtain ⟨p,q⟩ := ordMatches_shape _ _ _ hs _ m
  have h := p.symm.nodup d
  obtain ⟨f,u⟩ := ordRepresent_all cs Prod.fst (fun c => ordRotate c.1) h
    (fun c _ => (ordRotate_perm c.1).length_eq.symm)
  obtain ⟨w,v⟩ := ordRepresent_all cs Prod.fst Prod.snd h q
  have z : ordReads f w cs := fun c m' => ⟨u c m',(v c m').symm⟩
  exact ⟨f,w,(ordLabelled_iff _ _ _ hs _ _).mpr ⟨cs,m,z⟩,z⟩
theorem ordReads_agree (a : Times) (xs : Block) (s : Nat) (hs : s<n)
    (cs : List (OrdCycle n)) (m : cs ∈ ordMatches n a xs s)
    (f g : Times) (w v : Nat → Fin n × Nat) (p : ordReads f w cs) :
    ordReads g v cs ↔ ∀ i ∈ xs, f i=g i ∧ w i=v i := by
  have t := (ordMatches_shape _ _ _ hs _ m).1
  constructor
  · intro q i hi
    obtain ⟨c,u,b⟩ := List.mem_flatMap.mp (t.mem_iff.mpr hi)
    obtain ⟨e,z⟩ := p _ u
    obtain ⟨j,k⟩ := q _ u
    exact ⟨List.map_inj_left.mp (e.trans j.symm) _ b,List.map_inj_left.mp (z.symm.trans k) _ b⟩
  · intro q c u
    obtain ⟨e,z⟩ := p _ u
    have eq (i) (hi : i ∈ c.1) := q i (t.mem_iff.mp (List.mem_flatMap.mpr ⟨c,u,hi⟩))
    exact ⟨(List.map_congr_left (fun i hi => (eq i hi).1.symm)).trans e,
      z.trans (List.map_congr_left (fun i hi => (eq i hi).2))⟩
theorem ordRead_head (a : Times) (roots : List (Fin n)) (i : Nat) (xs : Block)
    (f : Times) (w : Nat → Fin n × Nat) (c : OrdCycle n)
    (h : ordValid a roots (i::xs) c)
    (r : c.1.map f = ordRotate c.1 ∧ c.2 = c.1.map w) :
    ∃ ys, ys.Perm xs ∧ (i::ys).map f=ys++[i] ∧ c=(i::ys,(i::ys).map w) := by
  obtain ⟨labels,v⟩ := c
  change labels.map f = ordRotate labels ∧ v = labels.map w at r
  obtain ⟨p,rfl⟩ := r
  cases labels with
  | nil => simp [ordValid] at h
  | cons j ys =>
    change ordValid a roots (i::xs) (j::ys,((w j).1,(w j).2)::ys.map w) at h
    rw [ordValid] at h
    obtain ⟨rfl,q,_⟩ := h
    exact ⟨ys,q,p,rfl⟩
theorem ordEncoding_unique (a : Times) (roots : List (Fin n)) (k : Nat) (xs : Block)
    (h : xs.Nodup) (bs ds : Blocks) (u : bs ∈ partitions k xs) (v : ds ∈ partitions k xs)
    (cs es : List (OrdCycle n)) (b : ordAll a roots bs cs) (d : ordAll a roots ds es)
    (f : Times) (w : Nat → Fin n × Nat) (p : ordReads f w cs) (q : ordReads f w es) :
    cs=es := by
  induction k generalizing xs roots bs ds cs es with
  | zero =>
    cases xs with
    | nil =>
      simp [partitions] at u v
      subst bs ds
      cases cs <;> cases es <;> simp_all [ordAll]
    | cons => simp [partitions] at u
  | succ k ih =>
    cases xs with
    | nil =>
      simp [partitions] at u v
      subst bs ds
      cases cs <;> cases es <;> simp_all [ordAll]
    | cons i xs =>
      obtain ⟨m,r⟩ := List.nodup_cons.mp h
      simp only [partitions,List.mem_flatMap,List.mem_map] at u v
      obtain ⟨l,u,ys,j,rfl⟩ := u
      obtain ⟨t,v,zs,g,rfl⟩ := v
      cases cs with
      | nil => simp [ordAll] at b
      | cons c cs =>
        cases es with
        | nil => simp [ordAll] at d
        | cons e es =>
          rw [ordAll] at b d
          obtain ⟨ls,a₁,a₂,a₃⟩ := ordRead_head _ _ _ _ _ _ _ b.1 (p c (by simp))
          obtain ⟨ts,b₁,b₂,b₃⟩ := ordRead_head _ _ _ _ _ _ _ d.1 (q e (by simp))
          have eq := ordPath_unique f i i ls ts a₂ b₂
            (fun h' => ordCuts_avoid _ _ m _ u (a₁.mem_iff.mp h'))
            (fun h' => ordCuts_avoid _ _ m _ v (b₁.mem_iff.mp h'))
          subst ts
          have same := ordCuts_same _ r _ _ u v (a₁.symm.trans b₁)
          subst t
          have nd := (List.nodup_append.mp ((ordCuts_perm _ _ u).symm.nodup r)).2.1
          have e' := ih _ _ nd _ _ j g _ _ b.2 d.2
            (fun z hz => p z (by simp [hz])) (fun z hz => q z (by simp [hz]))
          rw [a₃,b₃,e']
theorem ordReads_unique (a : Times) (xs : Block) (s : Nat) (hs : s<n) (d : xs.Nodup)
    (cs es : List (OrdCycle n)) (m : cs ∈ ordMatches n a xs s) (k : es ∈ ordMatches n a xs s)
    (f : Times) (w : Nat → Fin n × Nat) (p : ordReads f w cs) (q : ordReads f w es) :
    cs=es := by
  obtain ⟨bs,h,b,_⟩ := (ordMatches_iff _ _ _ hs _).mp m
  obtain ⟨ds,u,v,_⟩ := (ordMatches_iff _ _ _ hs _).mp k
  exact ordEncoding_unique _ _ _ _ d _ _ h u _ _ b v _ _ p q
def ordPlacement (a : Times) (xs : Block) (A : Nat → Fin n) :=
  xs.map (fun i => (A i,a i))
theorem ordRecord_iff (a : Times) (xs : Block) (s : Nat) (f : Times) (w : Nat → Fin n × Nat) :
    ordLabelled a xs s f w ↔ ordRoot [0] w xs ∧
      recordD xs (fun i => (w i).1) (ends (ordPlacement a xs (fun i => (w i).1))) s
        (xs.map f) ((xs.map f).map w) := by
  have endEq :
      ends ((xs.map f).map w) = ends (ordPlacement a xs (fun i => (w i).1)) ↔
      ∀ i ∈ xs, ordAt a f w i := by
    rw [eq_comm]
    simp only [ends,ordPlacement,List.map_map,Function.comp_def,List.map_inj_left,ordAt]
  have amount (p : (xs.map f).Perm xs) :
      span ((xs.map f).map w) = sigma xs (fun i => (w i).2) := by
    rw [span,List.map_map]
    exact ordSum_perm _ p
  constructor
  · rintro ⟨p,q,r,e⟩
    exact ⟨r,p,by rw [List.map_map]; rfl,endEq.mpr e,(amount p).trans q⟩
  · rintro ⟨r,p,_,e,t⟩
    exact ⟨p,(amount p).symm.trans t,r,endEq.mp e⟩
theorem ordRecord_lift (a : Times) (xs : Block) (s : Nat) (A : Nat → Fin n)
    (ys : Block) (v : Walks n) (d : xs.Nodup) (r : ordRoot [0] (fun i => (A i,0)) xs)
    (h : recordD xs A (ends (ordPlacement a xs A)) s ys v) :
    ∃ f g : Times, xs.map f=ys ∧ ys.map (fun i => (A i,g i))=v ∧
      ordLabelled a xs s f (fun i => (A i,g i)) := by
  obtain ⟨f,p⟩ := ordRepresent _ _ d h.1.length_eq.symm
  have l : ys.length = (v.map Prod.snd).length := by
    have m := congrArg List.length h.2.1
    simp only [List.length_map] at m ⊢
    exact m.symm
  obtain ⟨g,q⟩ := ordRepresent _ _ (h.1.symm.nodup d) l
  have e : ys.map (fun i => (A i,g i))=v := by
    have aux (u : Block) (w : Walks n)
        (p : w.map Prod.fst=u.map A) (q : u.map g=w.map Prod.snd) :
        u.map (fun i => (A i,g i))=w := by
      induction u generalizing w with
      | nil => cases w <;> simp_all
      | cons i u ih =>
        cases w with
        | nil => simp at p
        | cons z w =>
          rw [List.map_cons]
          have z' : (A i,g i)=z := Prod.ext (List.cons.inj p).1.symm (List.cons.inj q).1
          rw [z',ih _ (List.cons.inj p).2 (List.cons.inj q).2]
    exact aux _ _ h.2.1 q
  refine ⟨f,g,p,e,(ordRecord_iff _ _ _ _ _).mpr ⟨?_,?_⟩⟩
  · cases xs <;> exact r
  · rw [p,e]
    exact h
theorem ordRecord_success (a : Times) (xs : Block) (s : Nat) (A : Nat → Fin n)
    (ys : Block) (v : Walks n) (hs : s<n) (m : sigma xs a=2*n+s)
    (h : recordD xs A (ends (ordPlacement a xs A)) s ys v) :
    ∀ z, 2 ≤ visits (ordPlacement a xs A) z := by
  have t : span (ordPlacement a xs A)=2*n+s := by
    simp only [span,ordPlacement,List.map_map,Function.comp_def]
    exact m
  have k : ∃ u : Walks n, u.Perm v ∧ u.map Prod.fst=xs.map A := by
    obtain ⟨u,r,e⟩ := perm_liftD Prod.fst v _ (List.Perm.trans (List.Perm.of_eq h.2.1) (h.1.map A))
    exact ⟨u,r,e⟩
  obtain ⟨u,q,e⟩ := k
  apply (slack_matching _ _ t hs).mpr
  refine ⟨u,by rw [ordPlacement,List.map_map]; exact e,?_,?_⟩
  · rw [← h.2.2.1]
    exact q.map _
  · exact (ordPerm_sum (q.map Prod.snd)).trans h.2.2.2
theorem ordFinRange (r : Nat) : (List.finRange r).map Fin.val = List.range r := by
  apply List.ext_getElem <;> simp
variable {r s : Nat}
theorem ordLift (a : Times) (A : Nat → Fin n) (hr : 0 < r) (f g : Times)
    (m : ordLabelled a (List.range r) s f (fun i => (A i,g i))) :
    ∃ p : Fin r → Fin r, (∀ i, (p i).val = f i.val) ∧
      admissibleSpl (a ∘ Fin.val) s ⟨0,hr⟩ (A ∘ Fin.val,p,g ∘ Fin.val) := by
  let u : Fin r := ⟨0,hr⟩
  let b := fun i => if h : i<r then (⟨i,h⟩ : Fin r) else u
  have bv (i : Fin r) : b i.val = i := by simp [b,i.isLt]
  let p := fun i : Fin r => b (f i.val)
  let x := fun i : Fin r => A i.val
  let l := fun i : Fin r => a i.val
  let g' := fun i : Fin r => g i.val
  have fv (i : Fin r) : (p i).val = f i.val := by
    have z : f i.val < r := List.mem_range.mp (m.1.mem_iff.mp
      (List.mem_map.mpr ⟨_,List.mem_range.mpr i.isLt,rfl⟩))
    simp [p,b,z]
  have match' : admissibleSpl l s u (x,p,g') := by
    refine ⟨?_,?_,?_,?_⟩
    · have h := m.2.2.1
      cases r with
      | zero => omega
      | succ k =>
        simp only [List.range_succ_eq_map,ordRoot,List.mem_singleton] at h
        exact h
    · have h := m.1.map b
      rw [← ordFinRange] at h
      have id' : (List.finRange r).map (fun i => i) = List.finRange r :=
        congrFun List.map_id_fun _
      simpa only [List.map_map,Function.comp_def,bv,id'] using h
    · have h : sigma (List.range r) g = s := m.2.1
      rw [sigma,← ordFinRange,List.map_map] at h
      exact h
    · intro i
      change A i.val + Fin.ofNat n (a i.val) = A (p i).val + Fin.ofNat n (g (p i).val)
      rw [fv]
      exact m.2.2.2 _ (List.mem_range.mpr i.isLt)
  exact ⟨p,fv,match'⟩
def ordF (b : Nat → Fin r) (m : matchingSpl r n) : Times := fun j => (m.2.1 (b j)).val
def ordW (b : Nat → Fin r) (m : matchingSpl r n) := fun j => (m.1 (b j),m.2.2 (b j))
theorem ordLower (hr : 0<r) (b : Nat → Fin r) (e : ∀ i : Fin r, b i.val=i)
    (A : Fin r → Nat) (m : matchingSpl r n) (h : admissibleSpl A s ⟨0,hr⟩ m) :
    ordLabelled (A ∘ b) (List.range r) s (ordF b m) (ordW b m) := by
  obtain ⟨x,p,g⟩ := m
  obtain ⟨q,t,l,v⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · rw [← ordFinRange]
    simpa only [List.map_map,Function.comp_def,ordF,e] using t.map Fin.val
  · rw [sigma,← ordFinRange,List.map_map]
    simpa only [sigma,Function.comp_def,ordW,e] using l
  · have y := e ⟨0,hr⟩
    change b 0 = ⟨0,hr⟩ at y
    cases r with
    | zero => omega
    | succ k =>
      simp only [List.range_succ_eq_map,ordRoot,List.mem_singleton,ordW,y]
      exact q
  · intro i _
    simp only [ordAt,ordF,ordW,Function.comp_def,e]
    exact v _
theorem ordFin_read (hr : 0<r) (b : Nat → Fin r) (e : ∀ i : Fin r, b i.val=i)
    (A : Fin r → Nat) (hs : s<n) (cs : List (OrdCycle n))
    (m : cs ∈ ordMatches n (A ∘ b) (List.range r) s) :
    ∃ u : matchingSpl r n, admissibleSpl A s ⟨0,hr⟩ u ∧ ordReads (ordF b u) (ordW b u) cs := by
  obtain ⟨f,w,q,t⟩ := ordReads_exists _ _ _ hs (List.nodup_range) _ m
  obtain ⟨p,v,h⟩ := ordLift (A ∘ b) (fun j => (w j).1) hr f (fun j => (w j).2) q
  have y : (A ∘ b) ∘ Fin.val = A := by
    funext i
    simp [Function.comp_def,e]
  rw [y] at h
  refine ⟨_,h,(ordReads_agree _ _ _ hs _ m _ _ _ _ t).mpr ?_⟩
  intro j hj
  let i : Fin r := ⟨j,List.mem_range.mp hj⟩
  change f i.val=(p (b i.val)).val ∧ w i.val=((w (b i.val).val).1,(w (b i.val).val).2)
  rw [e,v]
  exact ⟨rfl,rfl⟩
theorem ordFin_unique (b : Nat → Fin r) (e : ∀ i : Fin r, b i.val=i) (A : Fin r → Nat)
    (hs : s<n) (cs : List (OrdCycle n)) (h : cs ∈ ordMatches n (A ∘ b) (List.range r) s)
    (u v : matchingSpl r n) (p : ordReads (ordF b u) (ordW b u) cs)
    (q : ordReads (ordF b v) (ordW b v) cs) : u=v := by
  have t := (ordReads_agree _ _ _ hs _ h _ _ _ _ p).mp q
  have g (i : Fin r) := t i.val (List.mem_range.mpr i.isLt)
  simp only [ordF,ordW,e,Prod.mk.injEq] at g
  exact Prod.ext (funext (fun i => (g i).2.1))
    (Prod.ext (funext (fun i => Fin.ext (g i).1)) (funext (fun i => (g i).2.2)))
theorem ordFin_perm (hr : 0<r) (A : Fin r → Nat) (hs : s<n) (ms : List (matchingSpl r n))
    (h : enumeratesSpl ms (admissibleSpl A s ⟨0,hr⟩))
    (b : Nat → Fin r) (e : ∀ i : Fin r, b i.val=i) :
    ∃ T, (ms.map T).Perm (ordMatches n (A ∘ b) (List.range r) s) ∧
      ∀ u ∈ ms, ordReads (ordF b u) (ordW b u) (T u) := by
  classical
  let L := ordMatches n (A ∘ b) (List.range r) s
  have proj (u : matchingSpl r n) :
      ∃ cs, u∈ms → cs ∈ L ∧ ordReads (ordF b u) (ordW b u) cs := by
    by_cases hu : u∈ms
    · obtain ⟨cs,m,p⟩ := (ordLabelled_iff _ _ _ hs _ _).mp
        (ordLower hr b e A _ ((h.2 _).mp hu))
      exact ⟨cs,fun _ => ⟨m,p⟩⟩
    · exact ⟨[],fun v => False.elim (hu v)⟩
  let T := fun u => Classical.choose (proj u)
  have t (u) (hu : u∈ms) : T u ∈ L ∧ ordReads (ordF b u) (ordW b u) (T u) :=
    Classical.choose_spec (proj u) hu
  have nd : (ms.map T).Nodup := by
    apply ordMap_unique _ h.1
    intro u hu v hv eq
    exact ordFin_unique b e A hs _ (t u hu).1 _ _ (t u hu).2 (eq.symm ▸ (t v hv).2)
  have perm : (ms.map T).Perm L := by
    apply nodup_permSpl nd (ordMatches_unique _ _ _ List.nodup_range hs)
    intro cs
    constructor
    · intro u
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp u
      exact (t v hv).1
    · intro m
      obtain ⟨v,hv,q⟩ := ordFin_read hr b e A hs _ m
      have k := (h.2 _).mpr hv
      exact List.mem_map.mpr ⟨v,k,ordReads_unique _ _ _ hs List.nodup_range _ _
        (t v k).1 m _ _ (t v k).2 q⟩
  exact ⟨T,perm,fun u hu => (t u hu).2⟩
theorem ordFin_size (hr : 0<r) (A : Fin r → Nat) (hs : s<n) (ms : List (matchingSpl r n))
    (h : enumeratesSpl ms (admissibleSpl A s ⟨0,hr⟩)) :
    ms.length = (sumPairs (partitions r ((List.finRange r).map A))
      (unscaled n (ordWeight n) s)).1 := by
  classical
  let b := fun i => if h : i<r then (⟨i,h⟩ : Fin r) else ⟨0,hr⟩
  have e (i : Fin r) : b i.val=i := by simp [b,i.isLt]
  obtain ⟨T,perm,_⟩ := ordFin_perm hr A hs ms h b e
  have size := perm.length_eq
  have ne : List.range r ≠ [] := fun g => by
    have := congrArg List.length g
    simp at this
    omega
  have equal : (List.range r).map (A ∘ b) = (List.finRange r).map A := by
    rw [← ordFinRange]
    simp only [List.map_map,Function.comp_def,e]
  rw [List.length_map,ordMatches_size _ _ _ ne,equal,List.length_map,List.length_finRange] at size
  exact size
def ordReanchor (i : Fin r) (m : matchingSpl r n) : matchingSpl r n :=
  (fun j => m.1 j + inv (m.1 i), m.2)
theorem ordReanchor_match (A : Fin r → Nat) (i j : Fin r) (m : matchingSpl r n)
    (h : admissibleSpl A s i m) : admissibleSpl A s j (ordReanchor j m) := by
  obtain ⟨x,p,g⟩ := m
  obtain ⟨_,q,l,e⟩ := h
  refine ⟨ai _,q,l,?_⟩
  intro k
  change x k + inv (x j) + Fin.ofNat n (A k) = x (p k) + inv (x j) + Fin.ofNat n (g (p k))
  rw [ordAdd_swap _ (inv (x j)),e,ordAdd_swap (x (p k)) (inv (x j))]
theorem ordReanchor_back (A : Fin r → Nat) (i j : Fin r) (m : matchingSpl r n)
    (h : admissibleSpl A s i m) : ordReanchor i (ordReanchor j m) = m := by
  obtain ⟨x,p,g⟩ := m
  obtain ⟨e,_⟩ := h
  refine Prod.ext ?_ rfl
  funext k
  change x k + inv (x j) + inv (x i + inv (x j)) = x k
  have nn : inv (inv (x j)) = x j := by
    apply (ordAdd_cancel _ _ (inv (x j))).mp
    rw [comm (inv (inv (x j))),ai,ai]
  rw [e,comm 0,Fin.add_zero,nn,cancel']
theorem ordReanchor_enum (A : Fin r → Nat) (i j : Fin r) (ms : List (matchingSpl r n))
    (h : enumeratesSpl ms (admissibleSpl A s i)) :
    enumeratesSpl (ms.map (ordReanchor j)) (admissibleSpl A s j) := by
  constructor
  · refine ordMap_unique _ h.1 ?_
    intro u hu v hv e
    have eq := congrArg (ordReanchor i) e
    rw [ordReanchor_back A i j u ((h.2 _).mp hu),
      ordReanchor_back A i j v ((h.2 _).mp hv)] at eq
    exact eq
  · intro m
    rw [List.mem_map]
    constructor
    · rintro ⟨u,p,rfl⟩
      exact ordReanchor_match _ _ _ _ ((h.2 _).mp p)
    · intro p
      exact ⟨_,(h.2 _).mpr (ordReanchor_match _ _ _ _ p),
        ordReanchor_back A j i _ p⟩
theorem ordM_exact (A : Fin r → Nat) (anchor : Fin r) (hs : s<n) (ms : List (matchingSpl r n))
    (h : enumeratesSpl ms (admissibleSpl A s anchor)) :
    ms.length = (sumPairs (partitions r ((List.finRange r).map A))
      (unscaled n (ordWeight n) s)).1 := by
  have hr : 0<r := Nat.lt_of_le_of_lt (Nat.zero_le _) anchor.isLt
  let j : Fin r := ⟨0,hr⟩
  have ok := ordReanchor_enum A anchor j ms h
  simpa only [List.length_map] using ordFin_size hr A hs _ ok
theorem ordReanchor_contact (j : Fin r) (m : matchingSpl r n) (t : Fin r × Fin r) :
    contactSpl (ordReanchor j m) t ↔ contactSpl m t := by
  obtain ⟨x,p,g⟩ := m
  unfold contactSpl ordReanchor meetsPool
  simp only
  have e (i k : Nat) :
      x t.1 + inv (x j) + Fin.ofNat n i = x t.2 + inv (x j) + Fin.ofNat n k ↔
      x t.1 + Fin.ofNat n i = x t.2 + Fin.ofNat n k := by
    rw [ordAdd_swap (x t.1),ordAdd_swap (x t.2),ordAdd_cancel]
  simp only [e]
theorem ordReanchor_external (j : Fin r) (m : matchingSpl r n) (t : Fin r × Fin r) :
    externalSpl (ordReanchor j m) t ↔ externalSpl m t := Iff.rfl
omit [NeZero n] in
theorem ordFin_orbit (b : Nat → Fin r) (e : ∀ i : Fin r, b i.val=i)
    (m : matchingSpl r n) (i j : Fin r) :
    orbitSpl (ordF b m) i.val j.val ↔ orbitSpl m.2.1 i j := by
  constructor
  · intro h F start step
    have u : F (b j.val) := by
      apply h (fun z => F (b z))
      · rw [e]; exact start
      · intro z hz
        rw [ordF,e]
        exact step _ hz
    rwa [e] at u
  · intro h F start step
    apply h (fun z => F z.val) start
    intro z hz
    have u := step z.val hz
    rwa [ordF,e] at u
theorem ordPath_orbit (f : Times) (i z : Nat) (ys : Block)
    (p : (i::ys).map f=ys++[z]) (j : Nat) (m : j ∈ i::ys) :
    orbitSpl f i j ∧ orbitSpl f j z := by
  induction ys generalizing i j with
  | nil =>
    have e : f i=z := (List.cons.inj p).1
    have u := List.mem_singleton.mp m
    subst j
    exact ⟨orbit_reflSpl _ _,e ▸ orbit_nextSpl _ _⟩
  | cons k ys ih =>
    have e : f i=k := (List.cons.inj p).1
    have q : orbitSpl f i k := e ▸ orbit_nextSpl _ _
    have t := ih k (List.cons.inj p).2
    rcases List.mem_cons.mp m with rfl|m'
    · exact ⟨orbit_reflSpl _ _,orbit_transSpl q (t k (by simp)).2⟩
    · exact ⟨orbit_transSpl q (t j m').1,(t j m').2⟩
omit [NeZero n] in
theorem ordMember_unique (cs : List (OrdCycle n)) (nd : (cs.flatMap Prod.fst).Nodup)
    (c d : OrdCycle n) (p : c ∈ cs) (q : d ∈ cs) (i : Nat) (u : i∈c.1) (v : i∈d.1) :
    c=d := by
  induction cs with
  | nil => contradiction
  | cons z cs ih =>
    rw [List.flatMap_cons,List.nodup_append] at nd
    rcases List.mem_cons.mp p with rfl|pc <;> rcases List.mem_cons.mp q with rfl|qd
    · rfl
    · exact False.elim (nd.2.2 i u i (List.mem_flatMap.mpr ⟨_,qd,v⟩) rfl)
    · exact False.elim (nd.2.2 i v i (List.mem_flatMap.mpr ⟨_,pc,u⟩) rfl)
    · exact ih nd.2.1 pc qd
omit [NeZero n] in
theorem ordReads_orbit (f : Times) (w : Nat → Fin n × Nat) (cs : List (OrdCycle n))
    (read : ordReads f w cs) (nd : (cs.flatMap Prod.fst).Nodup)
    (c d : OrdCycle n) (p : c∈cs) (q : d∈cs) (i j : Nat) (u : i∈c.1) (v : j∈d.1) :
    orbitSpl f i j ↔ c=d := by
  have h := (read _ p).1
  constructor
  · intro a
    have mem : j ∈ c.1 := by
      apply a (fun k => k ∈ c.1) u
      intro k hk
      have t : f k ∈ c.1.map f := List.mem_map.mpr ⟨k,hk,rfl⟩
      rw [h] at t
      exact (ordRotate_perm _).mem_iff.mp t
    exact ordMember_unique _ nd _ _ p q _ mem v
  · intro e
    subst d
    generalize c.1=xs at h u v
    cases xs with
    | nil => contradiction
    | cons z zs =>
      exact orbit_transSpl (ordPath_orbit f z z zs h i u).2 (ordPath_orbit f z z zs h j v).1
omit [NeZero n] in
theorem ordOrbit (b : Nat → Fin r) (e : ∀ i : Fin r, b i.val=i)
    (m : matchingSpl r n) (cs : List (OrdCycle n))
    (d : ordReads (ordF b m) (ordW b m) cs) (nd : (cs.flatMap Prod.fst).Nodup)
    (lt : ∀ k ∈ cs.flatMap Prod.fst, k<r) (c t : OrdCycle n) (hc : c ∈ cs) (ht : t ∈ cs)
    (i j : Nat) (hi : i ∈ c.1) (hj : j ∈ t.1) : orbitSpl m.2.1 (b i) (b j) ↔ c=t := by
  have u := e ⟨i,lt i (List.mem_flatMap.mpr ⟨c,hc,hi⟩)⟩
  have v := e ⟨j,lt j (List.mem_flatMap.mpr ⟨t,ht,hj⟩)⟩
  have ui : (b i).val=i := congrArg Fin.val u
  have vj : (b j).val=j := congrArg Fin.val v
  rw [← ordFin_orbit b e m,ui,vj]
  exact ordReads_orbit _ _ _ d nd c t hc ht i j hi hj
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
    (a,b,u) ∈ avdRow e g j xs ↔ b = j ∧ a ∈ xs ∧ avdOffset e g a j u := by
  simp [avdRow,avdOffset]
  constructor
  · rintro ⟨i,h,u',h',rfl,rfl,rfl⟩
    exact ⟨rfl,h,by split at h' <;> omega⟩
  · rintro ⟨rfl,h,h'⟩
    exact ⟨a,h,u,by split <;> omega,rfl,rfl,rfl⟩
theorem avd_list_mem (e g : Times) (xs : List Nat) (ord : xs.Pairwise (· < ·)) (i j u : Nat) :
    (i,j,u) ∈ avdList e g xs ↔ i ∈ xs ∧ j ∈ xs ∧ j < i ∧ avdOffset e g i j u := by
  induction xs with
  | nil => simp [avdList]
  | cons x xs ih =>
    obtain ⟨h,p⟩ := List.pairwise_cons.mp ord
    rw [avdList,List.mem_append,avd_row_mem,ih p,List.mem_cons,List.mem_cons]
    have hi := h i
    have hj := h j
    grind
theorem avd_nodup (e g : Times) (xs : List Nat) (ord : xs.Pairwise (· < ·)) :
    (avdList e g xs).Nodup := by
  have row (j : Nat) (ys : List Nat) (nd : ys.Nodup) : (avdRow e g j ys).Nodup := by
    induction ys with
    | nil => simp [avdRow]
    | cons y ys ih =>
      obtain ⟨a,b⟩ := List.nodup_cons.mp nd
      unfold avdRow
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨List.pairwise_map.mpr (List.nodup_range.imp (by grind)),ih b,?_⟩
      rintro z hz w hw rfl
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz
      exact a ((avd_row_mem e g j ys y j u).mp hw).2.1
  induction xs with
  | nil => simp [avdList]
  | cons x xs ih =>
    obtain ⟨h,p⟩ := List.pairwise_cons.mp ord
    rw [avdList,List.nodup_append]
    refine ⟨row x xs (p.imp (fun a => Nat.ne_of_lt a)),ih p,?_⟩
    rintro ⟨i,j,u⟩ hz w hw rfl
    have r := (avd_row_mem _ _ _ _ _ _ _).mp hz
    have q := (avd_list_mem _ _ _ p _ _ _).mp hw
    exact Nat.ne_of_lt (h j q.2.1) r.1.symm
theorem avd_row_bound (e g : Times) (j : Nat) (xs : List Nat) :
    (avdRow e g j xs).length ≤ xs.length * (g j + 1) := by
  unfold avdRow
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,
      List.length_cons,Nat.succ_mul]
    split <;> omega
theorem avd_list_bound (e g : Times) (xs : List Nat) :
    (avdList e g xs).length ≤ xs.length * (xs.length - 1) / 2 +
      (xs.length - 1) * (xs.map g).sum := by
  induction xs with
  | nil => simp [avdList]
  | cons j xs ih =>
    have aux (m : Nat) : (m+1) * m / 2 = m * (m-1) / 2 + m := by
      cases m with
      | zero => rfl
      | succ m =>
        rw [Nat.succ_sub_one,Nat.succ_mul (m+1) (m+1),Nat.mul_succ (m+1) m]
        omega
    have b := avd_row_bound e g j xs
    rw [Nat.mul_add,Nat.mul_one] at b
    have z := Nat.mul_le_mul_right (xs.map g).sum (Nat.sub_le xs.length 1)
    rw [avdList,List.length_append,List.length_cons,Nat.succ_sub_one,aux,
      List.map_cons,List.sum_cons,Nat.mul_add]
    omega
def avdPrior (d e : Times) (i j : Nat) :=
  d i < d j ∨ (d i = d j ∧ e i < e j)
theorem avd_choose_iff (a d e : Times) (ys : List Nat)
    (ord : ys.Pairwise (avdPrior d e)) (ok : ∀ i ∈ ys, a i ≤ d i) :
    choosesFirst a ys (ys.map d) ↔
      ∀ i ∈ ys, ∀ j ∈ ys, j < i → avdPrior d e i j → a j ≤ d i → False := by
  induction ys with
  | nil => simp [choosesFirst]
  | cons x xs ih =>
    obtain ⟨h,p⟩ := List.pairwise_cons.mp ord
    rw [List.map_cons,choosesFirst,ih p (fun i hi => ok i (List.mem_cons_of_mem _ hi))]
    constructor
    · rintro ⟨_,first,tail⟩ i hi j hj lt before ready
      rcases List.mem_cons.mp hi with rfl|hxi
      · rcases List.mem_cons.mp hj with rfl|hj
        · omega
        · exact Nat.not_le_of_lt lt (first j hj ready)
      rcases List.mem_cons.mp hj with rfl|hj
      · have := h i hxi
        unfold avdPrior at *
        omega
      exact tail i hxi j hj lt before ready
    · intro z
      refine ⟨ok _ List.mem_cons_self,?_,?_⟩
      · intro j hj q
        exact Nat.le_of_not_lt (fun l => z _ List.mem_cons_self j (List.mem_cons_of_mem _ hj)
          l (h _ hj) q)
      · exact fun i hi j hj => z i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj)
variable {n : Nat} [NeZero n]
def avdEnd (A : Nat → Fin n) (g : Times) (i : Nat) := A i + Fin.ofNat n (g i)
def avdHit (A : Nat → Fin n) (g : Times) (q : AvdEq) :=
  avdEnd A g q.1 = A q.2.1 + Fin.ofNat n q.2.2
def avdFree (xs : List Nat) (A : Nat → Fin n) (e g : Times) :=
  ∀ q ∈ avdList e g xs, ¬ avdHit A g q
theorem avd_offset_iff (r : Fin n) (A : Nat → Fin n) (e g : Times) (i j : Nat)
    (cut : clk r (A j) + g j < n) :
    (∃ u, avdOffset e g i j u ∧ avdHit A g (i,j,u)) ↔
    clk r (A j) ≤ clk r (avdEnd A g i) ∧ avdPrior (clk r ∘ avdEnd A g) e i j := by
  have endj : clk r (avdEnd A g j) = clk r (A j) + g j := by
    rw [avdEnd,clk_step,Nat.mod_eq_of_lt cut]
  simp only [avdOffset,avdHit,avdPrior,Function.comp_apply,endj]
  constructor
  · rintro ⟨u,p,h⟩
    have eq := congrArg (clk r) h
    rw [clk_step,Nat.mod_eq_of_lt (by omega)] at eq
    omega
  · rintro ⟨p,h⟩
    obtain ⟨u,b,q⟩ := (closed_clock r (A j,g j) cut (avdEnd A g i)).mpr
      ⟨p,show clk r (avdEnd A g i) ≤ clk r (A j) + g j by omega⟩
    change u ≤ g j at b
    change A j + Fin.ofNat n u = avdEnd A g i at q
    have eq := congrArg (clk r) q
    rw [clk_step,Nat.mod_eq_of_lt (by omega)] at eq
    exact ⟨u,by omega,q.symm⟩
theorem avd_greedy (r : Fin n) (xs ys : List Nat) (A : Nat → Fin n) (e g : Times)
    (inc : xs.Pairwise (· < ·)) (p : ys.Perm xs)
    (ord : ys.Pairwise (avdPrior (clk r ∘ avdEnd A g) e))
    (cut : ∀ i ∈ xs, clk r (A i) + g i < n) :
    choosesFirst (clk r ∘ A) ys (ys.map (clk r ∘ avdEnd A g)) ↔ avdFree xs A e g := by
  have ok (i) (h : i ∈ ys) : (clk r ∘ A) i ≤ (clk r ∘ avdEnd A g) i := by
    simp only [Function.comp_apply,avdEnd,clk_step,Nat.mod_eq_of_lt (cut i (p.mem_iff.mp h))]
    omega
  rw [avd_choose_iff _ _ e _ ord ok]
  constructor
  · rintro z ⟨i,j,u⟩ h t
    obtain ⟨hi,hj,l,b⟩ := (avd_list_mem _ _ _ inc i j u).mp h
    obtain ⟨a,d⟩ := (avd_offset_iff r A e g i j (cut j hj)).mp ⟨u,b,t⟩
    exact z i (p.mem_iff.mpr hi) j (p.mem_iff.mpr hj) l d a
  · intro z i hi j hj l d a
    obtain ⟨u,b,t⟩ := (avd_offset_iff r A e g i j (cut j (p.mem_iff.mp hj))).mpr ⟨a,d⟩
    exact z _ ((avd_list_mem e g xs inc i j u).mpr ⟨p.mem_iff.mp hi,p.mem_iff.mp hj,l,b⟩) t
omit [NeZero n] in
theorem avd_sort (xs : List Nat) (d : Times) (nd : xs.Nodup) :
    ∃ js, List.Perm js xs ∧ js.Pairwise (avdPrior d id) ∧ orderedD (js.map d) := by
  let cmp (i j : Nat) := decide (d i < d j ∨ (d i = d j ∧ i ≤ j))
  have tr (i j k) : cmp i j → cmp j k → cmp i k := by
    simp only [cmp,decide_eq_true_eq]
    omega
  have tot (i j) : (cmp i j || cmp j i) = true := by
    simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]
    omega
  have p := List.mergeSort_perm xs cmp
  have q := List.pairwise_mergeSort tr tot xs
  refine ⟨_,p,q.imp₂ ?_ (p.nodup_iff.mpr nd),List.pairwise_map.mpr (q.imp ?_)⟩
  · intro i j h ne
    simp only [cmp,decide_eq_true_eq] at h
    simp only [avdPrior,id]
    omega
  · intro i j h
    simp only [cmp,decide_eq_true_eq] at h
    omega
omit [NeZero n] in
theorem avd_assign (ys vs : List Nat) (nd : ys.Nodup) (sz : ys.length = vs.length) :
    ∃ f : Times, ys.map f = vs := by
  induction ys generalizing vs with
  | nil => exact ⟨fun _ => 0,(List.length_eq_zero_iff.mp sz.symm).symm⟩
  | cons y ys ih =>
    cases vs with
    | nil => simp at sz
    | cons v vs =>
      obtain ⟨h,p⟩ := List.nodup_cons.mp nd
      obtain ⟨f,hf⟩ := ih vs p (by simpa using sz)
      let g (i : Nat) := if i = y then v else f i
      have eq : ys.map g = ys.map f := by
        apply List.map_congr_left
        intro i hi
        exact ite_eq_right (by intro ex; subst i; exact h hi)
      refine ⟨g,?_⟩
      rw [List.map_cons,eq,hf,show g y=v from ite_eq_left rfl]
def avdWalk (ys : List Nat) (A : Nat → Fin n) (g : Times) : Walks n :=
  ys.map (fun i => (A i,g i))
def avdMatch (xs : List Nat) (A E : Nat → Fin n) (s : Nat) (e g : Times) :=
  (xs.map e).Perm xs ∧ (xs.map g).sum = s ∧ ∀ i ∈ xs, avdEnd A g i = E (e i)
theorem avd_record (xs ys js : List Nat) (A E : Nat → Fin n) (s : Nat) (e g : Times)
    (p : ys.Perm xs) (q : js.Perm xs) (m : ys.map e = js) :
    avdMatch xs A E s e g ↔ recordD xs A (js.map E) s ys (avdWalk ys A g) := by
  have a : (xs.map e).Perm xs := (p.symm.map e).trans (m ▸ q : (ys.map e).Perm xs)
  have b : (avdWalk ys A g).map Prod.fst = ys.map A := by
    simp [avdWalk,Function.comp_def]
  have c : span (avdWalk ys A g) = (xs.map g).sum := by
    simpa [span,avdWalk,Function.comp_def] using time_weight g ys xs p
  have d : ends (avdWalk ys A g) = ys.map (avdEnd A g) := by
    simp [avdWalk,ends,avdEnd,Function.comp_def]
  rw [recordD,avdMatch,c,d,← m,List.map_map,List.map_inj_left]
  simp only [a,p,b,true_and,Function.comp_apply,p.mem_iff]
  exact and_comm
theorem avd_pool (xs : List Nat) (A E : Nat → Fin n) (s : Nat) (hs : s < n)
    (nd : xs.Nodup) (w : Walks n) (m : span w = s)
    (st : (w.map Prod.fst).Perm (xs.map A)) (en : (ends w).Perm (xs.map E)) :
    ∃ (r : Fin n) (js : List Nat), js.Perm xs ∧ js.Pairwise (avdPrior (clk r ∘ E) id) ∧
      (∀ ys v, recordD xs A (js.map E) s ys v → ∀ p ∈ v, clk r p.1 + p.2 < n) ∧
      ∃ ys v, recordD xs A (js.map E) s ys v ∧
        choosesFirst (clk r ∘ A) ys (js.map (clk r ∘ E)) := by
  obtain ⟨r,h⟩ := vacantD w (by omega)
  obtain ⟨js,q,ord,ts⟩ := avd_sort xs (clk r ∘ E) nd
  have cut (ys v) (p : recordD xs A (js.map E) s ys v) : ∀ x ∈ v, clk r x.1 + x.2 < n := by
    have e : visits v = visits w := by
      apply same_flow _ _ (by rw [visits_mass,visits_mass,m,p.2.2.2])
      intro i
      rw [visits_flow,visits_flow,p.2.1,p.2.2.1,ticks_perm (p.1.map A),ticks_perm st,
        ticks_perm (q.map E),ticks_perm en]
    exact unwrap_list _ _ (by rwa [e])
  refine ⟨r,js,q,ord,cut,?_⟩
  obtain ⟨v,p,b⟩ := perm_liftD (fun x : Fin n × Nat => x.1 + Fin.ofNat n x.2)
    w (js.map E) (en.trans (q.symm.map E))
  obtain ⟨us,k,a⟩ := perm_liftD A xs (v.map Prod.fst) (st.symm.trans (p.symm.map _))
  have b' : ends v = js.map E := b
  have c : span v = s := (span_permD _ _ p).trans m
  have t := unwrap_record _ r _ _ a.symm (cut us v ⟨k,a.symm,b',c⟩)
  rw [b',List.map_map] at t
  obtain ⟨cost,ok,sz⟩ := walk_totalD _ _ _ _ t
  have len := k.length_eq.symm.trans sz
  have pre := schedule_prefix _ _ _ us ts ((schedule_iff _ _ _ _ len).mpr ⟨k,ok⟩)
  obtain ⟨ys,mem,greedy⟩ := greedy_exists _ _ _ len ts pre
  obtain ⟨l,valid⟩ := (schedule_iff _ _ _ _ len).mp mem
  obtain ⟨u,first,last,mass⟩ := timeline A r ys (js.map E) (by rwa [List.map_map])
  rw [List.map_map,time_weight _ _ _ (l.trans k.symm)] at mass
  change (v.map Prod.snd).sum = s at c
  exact ⟨ys,u,⟨l,first,last,by omega⟩,greedy⟩
theorem avd_labeled (r : Fin n) (xs ys js : List Nat) (A E : Nat → Fin n) (s : Nat)
    (e g : Times) (inc : xs.Pairwise (· < ·)) (p : ys.Perm xs)
    (q : js.Perm xs) (m : ys.map e = js) (h : avdMatch xs A E s e g)
    (ord : js.Pairwise (avdPrior (clk r ∘ E) id))
    (cut : ∀ zs v, recordD xs A (js.map E) s zs v → ∀ b ∈ v, clk r b.1 + b.2 < n) :
    choosesFirst (clk r ∘ A) ys (js.map (clk r ∘ E)) ↔ avdFree xs A e g := by
  have c := cut _ _ ((avd_record _ _ _ _ _ _ _ _ p q m).mp h)
  have z (i) (hi : i ∈ xs) : clk r (A i) + g i < n :=
    c (A i,g i) (List.mem_map.mpr ⟨i,p.mem_iff.mpr hi,rfl⟩)
  have o : ys.Pairwise (avdPrior (clk r ∘ avdEnd A g) e) := by
    rw [← m,List.pairwise_map] at ord
    refine ord.imp_of_mem ?_
    intro i j hi hj prior
    simp only [avdPrior,Function.comp_apply,h.2.2 _ (p.mem_iff.mp hi),h.2.2 _ (p.mem_iff.mp hj)]
    exact prior
  have eq : js.map (clk r ∘ E) = ys.map (clk r ∘ avdEnd A g) := by
    rw [← m,List.map_map]
    exact List.map_congr_left (fun i hi => congrArg (clk r) (h.2.2 i (p.mem_iff.mp hi)).symm)
  rw [eq]
  exact avd_greedy r xs ys A e g inc p o z
omit [NeZero n] in
theorem avd_walk_recover (ys : List Nat) (A : Nat → Fin n) (g : Times) (w : Walks n)
    (h : w.map Prod.fst = ys.map A) (k : ys.map g = w.map Prod.snd) :
    avdWalk ys A g = w := by
  unfold avdWalk
  induction ys generalizing w with
  | nil =>
    cases w <;> first | rfl | contradiction
  | cons y ys ih =>
    cases w with
    | nil => contradiction
    | cons p w =>
      simp only [List.map_cons,List.cons.injEq] at h k
      rw [List.map_cons,ih _ h.2 k.2,← h.1,k.1]
theorem avd_canonical (xs : List Nat) (A E : Nat → Fin n) (s : Nat) (hs : s < n)
    (inc : xs.Pairwise (· < ·)) (w : Walks n) (m : span w = s)
    (st : (w.map Prod.fst).Perm (xs.map A)) (en : (ends w).Perm (xs.map E)) :
    ∃ e g, avdMatch xs A E s e g ∧ avdFree xs A e g ∧
      ∀ f h, avdMatch xs A E s f h → avdFree xs A f h →
        ∀ i ∈ xs, f i = e i ∧ h i = g i := by
  have nd : xs.Nodup := inc.imp (fun lt => Nat.ne_of_lt lt)
  obtain ⟨r,js,q,ord,cut,ys,v,recY,first⟩ := avd_pool xs A E s hs nd w m st en
  have p := recY.1
  have ny := p.nodup_iff.mpr nd
  obtain ⟨e,em⟩ := avd_assign ys js ny (p.length_eq.trans q.length_eq.symm)
  have l := congrArg List.length recY.2.1
  simp only [List.length_map] at l
  obtain ⟨g,gm⟩ := avd_assign ys (v.map Prod.snd) ny (by rw [List.length_map,l])
  have recover := avd_walk_recover ys A g v recY.2.1 gm
  have h : avdMatch xs A E s e g := (avd_record _ _ _ _ _ _ _ _ p q em).mpr (by rwa [recover])
  refine ⟨e,g,h,(avd_labeled _ _ _ _ _ _ _ _ _ inc p q em h ord cut).mp first,?_⟩
  intro f u hf free
  obtain ⟨zs,z,fm⟩ := perm_liftD f xs js (hf.1.trans q.symm)
  have gf := (avd_labeled _ _ _ _ _ _ _ _ _ inc z q fm hf ord cut).mpr free
  have eq := greedy_unique _ _ _ _ gf first (z.trans p.symm)
  subst zs
  have recZ := (avd_record _ _ _ _ _ _ _ _ p q fm).mp hf
  have uv := walk_unique r _ _ (cut _ _ recZ) (cut _ _ recY)
    (recZ.2.1.trans recY.2.1.symm) (recZ.2.2.1.trans recY.2.2.1.symm)
  have ug : ys.map u = ys.map g := by
    rw [gm,← uv]
    simp [avdWalk,Function.comp_def]
  intro i hi
  exact ⟨List.map_inj_left.mp (fm.trans em.symm) i (p.mem_iff.mpr hi),
    List.map_inj_left.mp ug i (p.mem_iff.mpr hi)⟩
theorem avd_coverage (r : Nat) (A : Nat → Fin n) (a : Times) (s : Nat)
    (hs : s < n) (mass : ((List.range r).map a).sum = 2*n+s) :
    (∀ v, 2 ≤ visits (avdWalk (List.range r) A a) v) ↔
    ∃ e g, avdMatch (List.range r) A (avdEnd A a) s e g ∧ avdFree (List.range r) A e g ∧
      ∀ f h, avdMatch (List.range r) A (avdEnd A a) s f h → avdFree (List.range r) A f h →
        ∀ i < r, f i = e i ∧ h i = g i := by
  let xs := List.range r
  have spanA : span (avdWalk xs A a) = 2*n+s := by
    simpa [span,avdWalk,xs,Function.comp_def] using mass
  have labels (g : Times) : (avdWalk xs A g).map Prod.fst = xs.map A := by
    simp [avdWalk,Function.comp_def]
  have endMap (g : Times) : ends (avdWalk xs A g) = xs.map (avdEnd A g) := by
    simp [avdWalk,ends,avdEnd,Function.comp_def]
  rw [slack_matching _ s spanA hs,labels,endMap]
  constructor
  · rintro ⟨w,p,q,m⟩
    obtain ⟨e,g,h,b,z⟩ := avd_canonical xs A (avdEnd A a) s hs List.pairwise_lt_range w m
      (by rw [p]) q
    exact ⟨e,g,h,b,fun f u a b i hi => z f u a b i (List.mem_range.mpr hi)⟩
  · rintro ⟨e,g,h,_,_⟩
    refine ⟨avdWalk xs A g,labels _,?_,?_⟩
    · rw [endMap,List.map_congr_left h.2.2]
      simpa only [List.map_map,Function.comp_def] using h.1.map (avdEnd A a)
    · simpa [span,avdWalk,Function.comp_def,xs] using h.2.1
theorem avd_subsets_mem (qs t : List AvdEq) :
    t ∈ subsSV qs ↔ t.Sublist qs := by
  induction qs generalizing t with
  | nil => simp [subsSV]
  | cons q qs ih =>
    rw [subsSV,List.mem_append,List.mem_map,ih]
    constructor
    · rintro (h|⟨u,p,rfl⟩)
      · exact h.cons _
      · exact ((ih _).mp p).cons_cons _
    · intro h
      cases h with
      | cons _ h => exact Or.inl h
      | cons_cons _ h => exact Or.inr ⟨_,(ih _).mpr h,rfl⟩
theorem avd_subsets_unique (qs : List AvdEq) (nd : qs.Nodup) :
    (subsSV qs).Nodup := by
  induction qs with
  | nil => simp [subsSV]
  | cons q qs ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    rw [subsSV,List.nodup_append]
    refine ⟨ih b,List.pairwise_map.mpr ((ih b).imp (by grind)),?_⟩
    rintro u hu v hv rfl
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hv
    exact a (((avd_subsets_mem _ _).mp hu).subset List.mem_cons_self)
theorem avd_terms_bound (r s : Nat) (e g : Times) (mass : ((List.range r).map g).sum = s) :
    (subsSV (avdList e g (List.range r))).length ≤ 2^(r*(r-1)/2 + (r-1)*s) := by
  rw [sizeSV]
  apply Nat.pow_le_pow_right (by omega)
  simpa only [List.length_range,mass] using avd_list_bound e g (List.range r)
def avdRead (xs : Block) (i : Nat) : Nat := xs[i]?.getD 0
theorem avd_read (xs : Block) (r : Nat) (h : xs.length = r) :
    (List.range r).map (avdRead xs) = xs := by
  apply List.ext_getElem
  · simp [h]
  · intro i p q
    simp [avdRead,List.getElem?_eq_getElem q]
theorem avd_read_map (r : Nat) (f : Times) (i : Nat) (hi : i ∈ List.range r) :
    avdRead ((List.range r).map f) i = f i := by
  have h : i < ((List.range r).map f).length := by simpa using hi
  simp [avdRead,List.getElem?_eq_getElem h]
def avdCandidates (k s : Nat) : List (Block × Block) :=
  ordProduct (ordPerm (List.range (k+1))) (ordAlloc k s) Prod.mk
theorem avd_candidates_mem (k s : Nat) (q : Block × Block) :
    q ∈ avdCandidates k s ↔ q.1.Perm (List.range (k+1)) ∧ q.2.length = k+1 ∧ q.2.sum = s := by
  obtain ⟨e,g⟩ := q
  simp [avdCandidates,ordProduct_mem,ordPerm_mem,ordAlloc_mem]
theorem avd_candidates_unique (k s : Nat) : (avdCandidates k s).Nodup := by
  exact ordProduct_unique _ (ordPerm_unique List.nodup_range) (ordAlloc_unique _ _)
    (by intro x _ y _ u _ v _ h; cases h; exact ⟨rfl,rfl⟩)
theorem avd_candidates_data (k s : Nat) (q : Block × Block) (h : q ∈ avdCandidates k s) :
    (List.range (k+1)).map (avdRead q.1) = q.1 ∧
    (List.range (k+1)).map (avdRead q.2) = q.2 ∧
    q.1.Perm (List.range (k+1)) ∧ q.2.sum = s := by
  obtain ⟨p,l,m⟩ := (avd_candidates_mem _ _ _).mp h
  exact ⟨avd_read _ _ (p.length_eq.trans List.length_range),avd_read _ _ l,p,m⟩
def avdForbidden (k : Nat) (q : Block × Block) :=
  avdList (avdRead q.1) (avdRead q.2) (List.range (k+1))
theorem avd_bound (k s : Nat) :
    sigma (avdCandidates k s) (fun q => (subsSV (avdForbidden k q)).length) ≤
      factorial (k+1) * ordChoose (s+k) k * 2^((k+1)*k/2 + k*s) := by
  have size : (avdCandidates k s).length = factorial (k+1) * ordChoose (s+k) k := by
    rw [avdCandidates,ordProduct_size,ordPerm_size,List.length_range,ordAlloc_size]
  rw [← size]
  suffices ∀ l : List (Block × Block), l ⊆ avdCandidates k s →
      sigma l (fun q => (subsSV (avdForbidden k q)).length) ≤
        l.length * 2^((k+1)*k/2 + k*s) from this _ (fun _ h => h)
  intro l sub
  induction l with
  | nil => simp [sigma]
  | cons q l ih =>
    obtain ⟨h,t⟩ := List.cons_subset.mp sub
    obtain ⟨_,a,_,b⟩ := avd_candidates_data k s q h
    have z : (subsSV (avdForbidden k q)).length ≤ 2^((k+1)*k/2 + k*s) :=
      avd_terms_bound (k+1) s _ _ ((congrArg List.sum a).trans b)
    have x := ih t
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add z x
theorem avd_candidate (k s : Nat) (q : Block × Block) (h : q ∈ avdCandidates k s) :
    ((List.range (k+1)).map (avdRead q.1)).Perm (List.range (k+1)) ∧
    ((List.range (k+1)).map (avdRead q.2)).sum = s := by
  obtain ⟨a,b,p,m⟩ := avd_candidates_data k s q h
  rw [a,b]
  exact ⟨p,m⟩
theorem avd_match_coverage (r : Nat) (A : Nat → Fin n) (a : Times) (s : Nat)
    (hs : s < n) (mass : ((List.range r).map a).sum = 2*n+s) (e g : Times)
    (h : avdMatch (List.range r) A (avdEnd A a) s e g) :
    ∀ v, 2 ≤ visits (avdWalk (List.range r) A a) v := by
  have spanA : span (avdWalk (List.range r) A a) = 2*n+s := by
    simpa [span,avdWalk,Function.comp_def] using mass
  apply (slack_matching _ s spanA hs).mpr
  refine ⟨avdWalk (List.range r) A g,?_,?_,?_⟩
  · simp [avdWalk,Function.comp_def]
  · have endMap (b : Times) : ends (avdWalk (List.range r) A b) =
        (List.range r).map (avdEnd A b) := by
      simp [avdWalk,ends,avdEnd,Function.comp_def]
    rw [endMap,endMap,List.map_congr_left h.2.2]
    simpa only [List.map_map,Function.comp_def] using h.1.map (avdEnd A a)
  · simpa [span,avdWalk,Function.comp_def] using h.2.1
theorem avd_reindex (r : Nat) (A E : Nat → Fin n) (s : Nat) (e g : Times)
    (h : avdMatch (List.range r) A E s e g) (a : avdFree (List.range r) A e g) :
    let f := avdRead ((List.range r).map e)
    let u := avdRead ((List.range r).map g)
    avdMatch (List.range r) A E s f u ∧ avdFree (List.range r) A f u := by
  intro f u
  have fe (i) (hi : i ∈ List.range r) : f i = e i := avd_read_map r e i hi
  have ug (i) (hi : i ∈ List.range r) : u i = g i := avd_read_map r g i hi
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [List.map_congr_left fe]
    exact h.1
  · rw [List.map_congr_left ug]
    exact h.2.1
  · intro i hi
    rw [avdEnd,ug _ hi,fe _ hi]
    exact h.2.2 i hi
  · rintro ⟨i,j,v⟩ q hit
    obtain ⟨hi,hj,l,b⟩ := (avd_list_mem _ _ _ List.pairwise_lt_range i j v).mp q
    rw [avdOffset,ug _ hj,fe _ hi,fe _ hj] at b
    apply a _ ((avd_list_mem e g _ List.pairwise_lt_range i j v).mpr ⟨hi,hj,l,b⟩)
    simpa only [avdHit,avdEnd,ug _ hi] using hit
theorem avd_placement (k s : Nat) (a : Times) (A : Nat → Fin n) (hs : s < n)
    (mass : ((List.range (k+1)).map a).sum = 2*n+s) :
    markSV ((∀ v, 2 ≤ visits (avdWalk (List.range (k+1)) A a) v) ∧ A 0 = 0) =
    tot (avdCandidates k s) (fun q => markSV
      ((avdMatch (List.range (k+1)) A (avdEnd A a) s (avdRead q.1) (avdRead q.2) ∧ A 0 = 0) ∧
        avdFree (List.range (k+1)) A (avdRead q.1) (avdRead q.2))) := by
  let xs := List.range (k+1)
  let P (q : Block × Block) :=
    (avdMatch xs A (avdEnd A a) s (avdRead q.1) (avdRead q.2) ∧ A 0 = 0) ∧
      avdFree xs A (avdRead q.1) (avdRead q.2)
  by_cases h : (∀ v, 2 ≤ visits (avdWalk (List.range (k+1)) A a) v) ∧ A 0 = 0
  · rw [yesSV h]
    obtain ⟨e,g,m,f,u⟩ := (avd_coverage _ A a s hs mass).mp h.1
    let q : Block × Block := (xs.map e,xs.map g)
    have mem : q ∈ avdCandidates k s :=
      (avd_candidates_mem k s q).mpr ⟨m.1,by simp [q,xs],m.2.1⟩
    have ok : P q := by
      obtain ⟨p,b⟩ := avd_reindex _ _ _ _ _ _ m f
      exact ⟨⟨p,h.2⟩,b⟩
    refine (singleSV _ P (avd_candidates_unique k s) q mem ok ?_).symm
    intro t ht hp
    obtain ⟨d,r,_,_⟩ := avd_candidates_data k s t ht
    have eq := u _ _ hp.1.1 hp.2
    apply Prod.ext
    · exact d.symm.trans (List.map_congr_left (fun i hi => (eq i (List.mem_range.mp hi)).1))
    · exact r.symm.trans (List.map_congr_left (fun i hi => (eq i (List.mem_range.mp hi)).2))
  · rw [noSV h]
    have falseP (q) : ¬ P q := fun p => h ⟨avd_match_coverage _ _ _ _ hs mass _ _ p.1.1,p.1.2⟩
    suffices ∀ l, tot l (fun t => markSV (P t)) = 0 from (this _).symm
    intro l
    induction l with
    | nil => rfl
    | cons q l ih => rw [tc,noSV (falseP q),ih,Int.zero_add]
theorem avd_sum (k s : Nat) (a : Times) (l : List (Nat → Fin n)) (hs : s < n)
    (mass : ((List.range (k+1)).map a).sum = 2*n+s) :
    tot l (fun A => markSV ((∀ v, 2 ≤ visits (avdWalk (List.range (k+1)) A a) v) ∧ A 0 = 0)) =
    tot (avdCandidates k s) (fun q => tot l (fun A => markSV
      ((avdMatch (List.range (k+1)) A (avdEnd A a) s (avdRead q.1) (avdRead q.2) ∧ A 0 = 0) ∧
        avdFree (List.range (k+1)) A (avdRead q.1) (avdRead q.2)))) := by
  have swap (xs : List (Nat → Fin n)) (ys : List (Block × Block))
      (f : (Nat → Fin n) → (Block × Block) → Int) :
      tot xs (fun x => tot ys (f x)) = tot ys (fun y => tot xs (fun x => f x y)) := by
    induction xs with
    | nil =>
      induction ys with
      | nil => rfl
      | cons y ys ih => rw [tc,tn (fun x => f x y),Int.zero_add]; exact ih
    | cons x xs ih =>
      rw [tc,ih]
      clear ih
      induction ys <;> simp_all only [tn,tc] <;> omega
  rw [← swap l (avdCandidates k s) (fun A q => markSV
    ((avdMatch (List.range (k+1)) A (avdEnd A a) s (avdRead q.1) (avdRead q.2) ∧ A 0 = 0) ∧
      avdFree (List.range (k+1)) A (avdRead q.1) (avdRead q.2)))]
  exact congrArg (tot l) (funext (fun A => avd_placement k s a A hs mass))
theorem avd_inverse (xs : Block) (f : Times) (nd : xs.Nodup) (p : (xs.map f).Perm xs) :
    ∃ e : Times, (xs.map e).Perm xs ∧ ∀ i ∈ xs, e (f i) = i ∧ f (e i) = i := by
  obtain ⟨ys,q,m⟩ := perm_liftD f xs xs p
  obtain ⟨e,d⟩ := avd_assign xs ys nd q.length_eq.symm
  have perm : (xs.map e).Perm xs := by rwa [d]
  have fe (i) (hi : i ∈ xs) : f (e i) = i := by
    have eq : xs.map (f ∘ e) = xs.map id := by rw [← List.map_map,d,m,List.map_id]
    exact List.map_inj_left.mp eq i hi
  refine ⟨e,perm,?_⟩
  intro i hi
  refine ⟨?_,fe i hi⟩
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (perm.mem_iff.mpr hi)
  rw [fe j hj]
theorem avd_from_ord (r : Nat) (A : Nat → Fin n) (a : Times) (s : Nat) (f g : Times)
    (m : ordLabelled a (List.range r) s f (fun i => (A i, g i))) :
    ∃ e, avdMatch (List.range r) A (avdEnd A a) s e g ∧
      ∀ i ∈ List.range r, e (f i) = i ∧ f (e i) = i := by
  obtain ⟨e,p,h⟩ := avd_inverse _ _ List.nodup_range m.1
  refine ⟨e,⟨p,m.2.1,?_⟩,h⟩
  intro i hi
  have t := m.2.2.2 (e i) (p.mem_iff.mp (List.mem_map.mpr ⟨i,hi,rfl⟩))
  unfold ordAt at t
  rw [(h i hi).2] at t
  exact t.symm
theorem avd_ord (r : Nat) (A : Nat → Fin n) (a : Times) (s : Nat) (hs : s < n)
    (mass : ((List.range r).map a).sum = 2*n+s) (root : A 0 = 0) :
    (∀ v, 2 ≤ visits (avdWalk (List.range r) A a) v) ↔
      ∃ f g : Times, ordLabelled a (List.range r) s f (fun i => (A i, g i)) := by
  constructor
  · intro h
    obtain ⟨e,g,m,_,_⟩ := (avd_coverage _ _ _ _ hs mass).mp h
    obtain ⟨f,p,inv⟩ := avd_inverse _ _ List.nodup_range m.1
    refine ⟨f,g,p,m.2.1,?_,?_⟩
    · cases r <;> simp [List.range_succ_eq_map,ordRoot,root]
    · intro i hi
      have t := m.2.2 (f i) (p.mem_iff.mp (List.mem_map.mpr ⟨i,hi,rfl⟩))
      rw [(inv i hi).2] at t
      exact t.symm
  · rintro ⟨f,g,h⟩
    obtain ⟨e,p,_⟩ := avd_from_ord _ _ _ _ _ _ h
    exact avd_match_coverage r A a s hs mass e g p
theorem avd_free_disjoint (r : Nat) (A : Nat → Fin n) (e g : Times)
    (h : ∀ i < r, ∀ j < r, i ≠ j → ¬meetsPool (A i,g i) (A j,g j)) :
    avdFree (List.range r) A e g := by
  rintro ⟨i,j,u⟩ mem hit
  obtain ⟨a,b,lt,q⟩ := (avd_list_mem _ _ _ List.pairwise_lt_range i j u).mp mem
  apply h i (List.mem_range.mp a) j (List.mem_range.mp b) (Nat.ne_of_gt lt)
  unfold avdOffset at q
  exact ⟨g i,u,Nat.le_refl _,show u ≤ g j by omega,hit⟩
theorem avd_ord_unique (r : Nat) (A : Nat → Fin n) (a : Times) (s : Nat) (hs : s < n)
    (mass : ((List.range r).map a).sum = 2*n+s)
    (free : ∀ f g : Times, ordLabelled a (List.range r) s f (fun i => (A i, g i)) →
      ∀ i < r, ∀ j < r, i ≠ j → ¬meetsPool (A i,g i) (A j,g j)) (f g h u : Times)
    (m : ordLabelled a (List.range r) s f (fun i => (A i, g i)))
    (p : ordLabelled a (List.range r) s h (fun i => (A i, u i))) :
    ∀ i < r, f i = h i ∧ g i = u i := by
  obtain ⟨e,me,ef⟩ := avd_from_ord _ _ _ _ _ _ m
  obtain ⟨b,mb,bh⟩ := avd_from_ord _ _ _ _ _ _ p
  have cov := avd_match_coverage _ _ _ _ hs mass _ _ me
  obtain ⟨_,_,_,_,z⟩ := (avd_coverage _ _ _ _ hs mass).mp cov
  have x := z e g me (avd_free_disjoint _ _ _ _ (free _ _ m))
  have y := z b u mb (avd_free_disjoint _ _ _ _ (free _ _ p))
  intro i hi
  have mem := List.mem_range.mpr hi
  have fi := m.1.mem_iff.mp (List.mem_map.mpr ⟨i,mem,rfl⟩ : f i ∈ (List.range r).map f)
  have lt := List.mem_range.mp fi
  have eq : b (f i) = i := (y _ lt).1.trans ((x _ lt).1.symm.trans (ef _ mem).1)
  exact ⟨(bh _ fi).2.symm.trans (congrArg h eq),(x i hi).2.trans (y i hi).2.symm⟩
theorem avd_ie (k s : Nat) (a : Times) (l : List (Nat → Fin n)) (hs : s < n)
    (mass : ((List.range (k+1)).map a).sum = 2*n+s) :
    tot l (fun A => markSV ((∀ v, 2 ≤ visits (avdWalk (List.range (k+1)) A a) v) ∧ A 0 = 0)) =
    tot (avdCandidates k s) (fun q => tot (subsSV (avdForbidden k q)) (fun t =>
      (-1:Int)^t.length * tot l (fun A => markSV
        ((avdMatch (List.range (k+1)) A (avdEnd A a) s (avdRead q.1) (avdRead q.2) ∧ A 0 = 0) ∧
          ∀ b ∈ t, avdHit A (avdRead q.2) b)))) := by
  rw [avd_sum k s a l hs mass]
  apply congrArg (tot (avdCandidates k s))
  funext q
  exact ieSV l (fun A =>
    avdMatch (List.range (k+1)) A (avdEnd A a) s (avdRead q.1) (avdRead q.2) ∧ A 0 = 0)
    (fun b A => avdHit A (avdRead q.2) b) (avdForbidden k q)
end Circle
namespace Circle
theorem filterCutsUspl {α : Type} (l : List α) (A : α → Nat) (p : α → Bool) :
    ((l.filter p).map A, (l.filter (fun z => !(p z))).map A) ∈ cuts (l.map A) := by
  induction l with
  | nil => simp [cuts]
  | cons i l ih =>
    rw [List.map_cons,cuts,List.mem_append]
    cases h : p i with
    | true =>
      left
      simp only [List.filter_cons,h,ite_true,Bool.not_true, Bool.false_eq_true,
        ite_false,List.map_cons]
      exact List.mem_map.mpr ⟨_,ih,rfl⟩
    | false =>
      right
      simp only [List.filter_cons,h,Bool.false_eq_true,ite_false,Bool.not_false,
        ite_true,List.map_cons]
      exact List.mem_map.mpr ⟨_,ih,rfl⟩
theorem feasibleUspl {n r s : Nat} (A : Fin r → Nat) (P : Fin r → Prop)
    (h : feasibleSpl n A s P) : splitSpc n s ((List.finRange r).map A) := by
  classical
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩,t⟩ := h
  let p := fun z => decide (P z)
  apply (split_iffSpc _ _ _).mpr
  refine ⟨_,_,filterCutsUspl _ A p,?_,?_,?_⟩
  · have e : A i ∈ ((List.finRange r).filter p).map A := by
      exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true hi⟩,rfl⟩
    exact List.ne_nil_of_mem e
  · have e : A j ∈ ((List.finRange r).filter (fun z => !(p z))).map A := by
      exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_finRange _,by simp [p,hj]⟩,rfl⟩
    exact List.ne_nil_of_mem e
  · exact Nat.le.intro t
variable {n r s : Nat} [NeZero n]
theorem disjointUspl (a : Times) (A : Nat → Fin n) (hr : 0 < r) (hs : s < n)
    (no : splitSpc n s ((List.range r).map a) = false) (f g : Times)
    (m : ordLabelled a (List.range r) s f (fun i => (A i,g i))) :
    (∀ i < r, ∀ j < r, orbitSpl f i j) ∧
    ∀ i < r, ∀ j < r, i ≠ j → ¬meetsPool (A i,g i) (A j,g j) := by
  obtain ⟨p,fv,match'⟩ := ordLift _ _ hr _ _ m
  let l := fun i : Fin r => a i.val
  have no' (P) (e : feasibleSpl n l s P) : False := by
    have h := feasibleUspl l P e
    rw [← ordFinRange,List.map_map] at no
    exact Bool.noConfusion (no.symm.trans h)
  have all (i j : Fin r) : orbitSpl p i j := by
    apply Classical.byContradiction
    intro h
    exact no' _ (orbit_feasibleSpl _ _ hs _ _ _ _ match' i j h)
  constructor
  · intro i hi j hj P a0 step
    apply all ⟨i,hi⟩ ⟨j,hj⟩ (fun k => P k.val) a0
    intro z h
    rw [fv]
    exact step z.val h
  · intro i hi j hj ne meet
    let I : Fin r := ⟨i,hi⟩
    let J : Fin r := ⟨j,hj⟩
    obtain ⟨P,e,_⟩ := cut_of_contactSpl _ _ hs _ _ _ _ match' I J
      (fun t => ne (congrArg Fin.val t)) meet (all I J)
    exact no' P e
def wordsUspl (n : Nat) : Nat → List (List (Fin n))
  | 0 => [[]]
  | k+1 => ordProduct (List.finRange n) (wordsUspl n k) List.cons
theorem words_memUspl (n k : Nat) (x : List (Fin n)) :
    x ∈ wordsUspl n k ↔ x.length=k := by
  induction k generalizing x with
  | zero => simp [wordsUspl]
  | succ k ih =>
    cases x <;> simp [wordsUspl,ordProduct_mem,ih,List.mem_finRange]
theorem words_uniqueUspl (n k : Nat) : (wordsUspl n k).Nodup := by
  induction k with
  | zero => simp [wordsUspl]
  | succ k ih =>
    exact ordProduct_unique _ (List.nodup_finRange _) ih
      (fun _ _ _ _ _ _ _ _ e => List.cons.inj e)
def anchorUspl (n : Nat) [NeZero n] (r : Nat) :=
  (wordsUspl n (r-1)).map (0 :: ·)
theorem anchor_uniqueUspl (n : Nat) [NeZero n] (r : Nat) : (anchorUspl n r).Nodup :=
  ordMap_unique _ (words_uniqueUspl n (r-1)) (fun _ _ _ _ h => (List.cons.inj h).2)
def siteUspl (x : List (Fin n)) (i : Nat) : Fin n := x[i]?.getD 0
theorem anchor_memUspl (hr : 0<r) (x : List (Fin n)) :
    x ∈ anchorUspl n r ↔ x.length=r ∧ siteUspl x 0 = 0 := by
  cases x with
  | nil => simp [anchorUspl,Nat.ne_of_lt hr]
  | cons y xs =>
    simp [anchorUspl,words_memUspl,siteUspl,eq_comm (a := y)]
    omega
theorem site_mapUspl (r : Nat) (f : Nat → Fin n) (i : Nat) (hi : i<r) :
    siteUspl ((List.range r).map f) i = f i := by
  have h : i < ((List.range r).map f).length := by simpa using hi
  simp [siteUspl,List.getElem?_eq_getElem h]
theorem map_siteUspl (x : List (Fin n)) (l : x.length=r) :
    (List.range r).map (siteUspl x) = x := by
  apply List.ext_getElem
  · simp [l]
  · intro i hi hj
    simp [siteUspl,List.getElem?_eq_getElem hj]
theorem walkUspl (x : List (Fin n)) (a : Block) (l : x.length=r) (u : a.length=r) :
    x.zip a = avdWalk (List.range r) (siteUspl x) (avdRead a) := by
  apply List.ext_getElem
  · simp [avdWalk,l,u]
  · intro i hi hj
    have p : i < x.length := by simp [avdWalk] at hj; omega
    have q : i < a.length := by omega
    simp [avdWalk,siteUspl,avdRead,List.getElem?_eq_getElem p,List.getElem?_eq_getElem q]
theorem product_totUspl {α β γ : Type} (xs : List α) (ys : List β) (f : α → β → γ)
    (g : γ → Int) :
    tot (ordProduct xs ys f) g = tot xs (fun x => tot ys (fun y => g (f x y))) := by
  induction xs <;> simp_all [tot,ordProduct,List.sum_append,Function.comp_def]
theorem fullUspl (a : Block) (p : Profile n) :
    placements a p = tot (wordsUspl n a.length)
      (fun x => covered (fun v => p v + visits (x.zip a) v)) := by
  induction a generalizing p with
  | nil => simp [placements,wordsUspl,visits]
  | cons a t ih =>
    rw [placements,List.length_cons,wordsUspl,product_totUspl]
    simp only [S,ih,List.zip_cons_cons,visits,Int.add_assoc]
theorem tot_congrUspl {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ x ∈ xs, f x = g x) : tot xs f = tot xs g :=
  congrArg List.sum (List.map_congr_left h)
theorem anchoredUspl (a : Nat) (as : Block) (len : (a::as).length = r) :
    placements as (arc (0 : Fin n) a) = tot (anchorUspl n r) (fun x =>
      markSV (∀ v, 2 ≤ visits (avdWalk (List.range r) (siteUspl x) (avdRead (a::as))) v)) := by
  subst r
  rw [fullUspl,anchorUspl,List.length_cons,Nat.succ_sub_one]
  unfold tot
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  have len := (words_memUspl _ _ _).mp hx
  have eq := walkUspl ((0 : Fin n)::x) (a::as) (congrArg Nat.succ len) rfl
  simp only [Function.comp_def]
  rw [← eq,covered_spec]
  simp only [List.zip_cons_cons,visits]
  split
  · rename_i h; exact (yesSV h).symm
  · rename_i h; exact (noSV h).symm
theorem swapUspl {α β : Type} (xs : List α) (ys : List β) (f : α → β → Int) :
    tot xs (fun x => tot ys (f x)) = tot ys (fun y => tot xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [tc,tn (fun x => f x y),Int.zero_add]; exact ih
  | cons x xs ih =>
    rw [tc,ih]
    clear ih
    induction ys <;> simp_all only [tn,tc] <;> omega
theorem countUspl {α β : Type} (xs : List α) (ys : List β) (P : α → Prop) (R : α → β → Prop)
    (nx : xs.Nodup) (ny : ys.Nodup)
    (row : ∀ x ∈ xs, P x ↔ ∃ y ∈ ys, R x y)
    (uniq : ∀ x ∈ xs, ∀ y ∈ ys, ∀ z ∈ ys, R x y → R x z → y=z)
    (col : ∀ y ∈ ys, ∃ x ∈ xs, R x y ∧ ∀ z ∈ xs, R z y → z=x) :
    tot xs (fun x => markSV (P x)) = (ys.length : Int) := by
  have u : tot xs (fun x => markSV (P x)) =
      tot xs (fun x => tot ys (fun y => markSV (R x y))) := by
    apply tot_congrUspl
    intro x hx
    by_cases p : P x
    · obtain ⟨y,hy,q⟩ := (row x hx).mp p
      rw [yesSV p]
      exact (singleSV _ _ ny y hy q (fun z hz h => uniq x hx z hz y hy h q)).symm
    · rw [noSV p]
      have t (y) (hy : y ∈ ys) : markSV (R x y) = 0 :=
        noSV (fun h => p ((row x hx).mpr ⟨y,hy,h⟩))
      rw [tot_congrUspl _ _ (fun _ => 0) t]
      clear t col row uniq ny
      induction ys with
      | nil => rfl
      | cons y ys ih => rw [tc,Int.zero_add,← ih]
  have one (y) (hy : y ∈ ys) : tot xs (fun x => markSV (R x y)) = 1 := by
    obtain ⟨x,hx,q,d⟩ := col y hy
    exact singleSV _ (fun x => R x y) nx x hx q d
  rw [u,swapUspl xs ys (fun x y => markSV (R x y)),tot_congrUspl _ _ (fun _ => 1) one]
  clear one col row uniq ny u
  induction ys with
  | nil => rfl
  | cons y ys ih => rw [tc,List.length_cons,Int.natCast_add,ih,Int.add_comm]; rfl
theorem fin_readUspl {α : Type} (A : Fin r → α) (f : Nat → α)
    (e : (List.range r).map f = (List.finRange r).map A) (i : Fin r) : f i.val=A i := by
  rw [← ordFinRange,List.map_map] at e
  exact List.map_inj_left.mp e _ (List.mem_finRange _)
theorem fin_walkUspl (A : Fin r → Nat) (x : List (Fin n)) :
    avdWalk (List.range r) (siteUspl x) (avdRead ((List.finRange r).map A)) =
      (List.finRange r).map (fun i => (siteUspl x i.val, A i)) := by
  have l : ((List.finRange r).map A).length = r := by simp
  rw [avdWalk,← ordFinRange,List.map_map]
  apply List.map_congr_left
  intro i _
  exact Prod.ext rfl (fin_readUspl A _ (avd_read _ _ l) i)
theorem fin_siteUspl (y : Fin r → Fin n) (i : Fin r) :
    siteUspl ((List.finRange r).map y) i.val = y i :=
  fin_readUspl _ _ (map_siteUspl _ (by simp)) i
theorem fin_headUspl (r : Nat) (hr : 0<r) (A : Fin r → Nat) :
    A ⟨0,hr⟩ :: (((List.finRange r).map A).drop 1) = (List.finRange r).map A := by
  have eq := fin_readUspl A _ (avd_read _ _ (by simp)) ⟨0,hr⟩
  have l : ((List.finRange r).map A).length = r := by simp
  generalize (List.finRange r).map A = b at *
  cases b with
  | nil => simp at l; omega
  | cons y ys => simp [avdRead] at eq; simp [eq]
theorem placementsUspl (r : Nat) (hr : 0<r) (A : Fin r → Nat) (xs : List (Fin r → Fin n))
    (enum : enumeratesSpl xs (fun x => x ⟨0,hr⟩=0 ∧
      ∀ v, 2 ≤ visits ((List.finRange r).map (fun i => (x i,A i))) v)) :
    placements (((List.finRange r).map A).drop 1) (arc (0 : Fin n) (A ⟨0,hr⟩)) =
      (xs.length : Int) := by
  rw [anchoredUspl _ _ (show (A ⟨0,hr⟩ :: (((List.finRange r).map A).drop 1)).length=r by
    rw [fin_headUspl]; simp),fin_headUspl]
  let R := fun (x : List (Fin n)) (y : Fin r → Fin n) => x=(List.finRange r).map y
  apply countUspl _ _ _ R (anchor_uniqueUspl _ _) enum.1
  · intro x hx
    obtain ⟨sz,z⟩ := (anchor_memUspl hr _).mp hx
    rw [fin_walkUspl]
    constructor
    · intro h
      refine ⟨fun i => siteUspl x i.val,(enum.2 _).mpr ⟨z,h⟩,?_⟩
      have e := map_siteUspl x sz
      rw [← ordFinRange,List.map_map] at e
      exact e.symm
    · rintro ⟨y,hy,t⟩
      rw [show x=(List.finRange r).map y from t]
      simpa only [fin_siteUspl] using ((enum.2 _).mp hy).2
  · intro x _ y _ z _ h k
    have e : (List.finRange r).map y = (List.finRange r).map z := Eq.trans (Eq.symm h) k
    exact funext (fun i => List.map_inj_left.mp e _ (List.mem_finRange _))
  · intro y hy
    refine ⟨(List.finRange r).map y,(anchor_memUspl hr _).mpr ⟨by simp,?_⟩,rfl,fun _ _ e => e⟩
    exact (fin_siteUspl y ⟨0,hr⟩).trans ((enum.2 y).mp hy).1
def readsUspl (x : List (Fin n)) (cs : List (OrdCycle n)) :=
  ∃ f g : Times, ordReads f (fun i => (siteUspl x i,g i)) cs
theorem rowUspl (a : Times) (hr : 0<r) (hs : s<n)
    (mass : ((List.range r).map a).sum = 2*n+s)
    (x : List (Fin n)) (hx : x ∈ anchorUspl n r) :
    (∀ v, 2 ≤ visits (avdWalk (List.range r) (siteUspl x) a) v) ↔
      ∃ cs ∈ ordMatches n a (List.range r) s, readsUspl x cs := by
  rw [avd_ord _ _ _ _ hs mass ((anchor_memUspl hr _).mp hx).2]
  constructor
  · rintro ⟨f,g,m⟩
    obtain ⟨cs,h,u⟩ := (ordLabelled_iff _ _ _ hs _ _).mp m
    exact ⟨cs,h,f,g,u⟩
  · rintro ⟨cs,h,f,g,u⟩
    exact ⟨f,g,(ordLabelled_iff _ _ _ hs _ _).mpr ⟨cs,h,u⟩⟩
theorem uniqueUspl (a : Times) (hr : 0<r) (hs : s<n)
    (mass : ((List.range r).map a).sum = 2*n+s)
    (no : splitSpc n s ((List.range r).map a) = false)
    (x : List (Fin n)) (cs ds : List (OrdCycle n))
    (h : cs ∈ ordMatches n a (List.range r) s) (k : ds ∈ ordMatches n a (List.range r) s)
    (p : readsUspl x cs) (q : readsUspl x ds) : cs=ds := by
  obtain ⟨f,g,u⟩ := p
  obtain ⟨f',g',v⟩ := q
  have eq := avd_ord_unique _ (siteUspl x) a _ hs mass
    (fun _ _ m => (disjointUspl _ _ hr hs no _ _ m).2) f g f' g'
    ((ordLabelled_iff _ _ _ hs _ _).mpr ⟨cs,h,u⟩)
    ((ordLabelled_iff _ _ _ hs _ _).mpr ⟨ds,k,v⟩)
  apply ordReads_unique _ _ _ hs List.nodup_range _ _ h k _ _ u
  apply (ordReads_agree _ _ _ hs _ k _ _ _ _ v).mpr
  intro i hi
  obtain ⟨e,t⟩ := eq i (List.mem_range.mp hi)
  exact ⟨e.symm,Prod.ext rfl t.symm⟩
theorem columnUspl (a : Times) (hr : 0<r) (hs : s<n) (cs : List (OrdCycle n))
    (h : cs ∈ ordMatches n a (List.range r) s) :
    ∃ x ∈ anchorUspl n r, readsUspl x cs ∧ ∀ y ∈ anchorUspl n r, readsUspl y cs → y=x := by
  obtain ⟨f,w,m,u⟩ := ordReads_exists _ _ _ hs List.nodup_range _ h
  let z := fun i => (w i).1
  have root : z 0=0 := by
    have t := m.2.2.1
    cases r with
    | zero => omega
    | succ k =>
      simp only [List.range_succ_eq_map,ordRoot,List.mem_singleton] at t
      exact t
  refine ⟨(List.range r).map z,(anchor_memUspl hr _).mpr ⟨by simp,?_⟩,⟨f,fun i => (w i).2,?_⟩,?_⟩
  · rw [site_mapUspl _ _ _ hr,root]
  · apply (ordReads_agree _ _ _ hs _ h _ _ _ _ u).mpr
    intro i hi
    exact ⟨rfl,Prod.ext (site_mapUspl _ z _ (List.mem_range.mp hi)).symm rfl⟩
  · rintro y hy ⟨f',g',v⟩
    have e := (ordReads_agree _ _ _ hs _ h _ _ _ _ u).mp v
    refine (map_siteUspl y ((anchor_memUspl hr _).mp hy).1).symm.trans ?_
    exact List.map_congr_left (fun i hi => (congrArg Prod.fst (e i hi).2).symm)
theorem match_countUspl (a : Times) (hr : 0<r) (hs : s<n)
    (mass : ((List.range r).map a).sum = 2*n+s)
    (no : splitSpc n s ((List.range r).map a) = false) :
    tot (anchorUspl n r) (fun x => markSV
      (∀ v, 2 ≤ visits (avdWalk (List.range r) (siteUspl x) a) v)) =
      ((ordMatches n a (List.range r) s).length : Int) := by
  apply countUspl _ _ _ readsUspl (anchor_uniqueUspl _ _) (ordMatches_unique _ _ _ List.nodup_range hs)
    (rowUspl _ hr hs mass) _ (columnUspl _ hr hs)
  exact fun x _ cs h ds k => uniqueUspl _ hr hs mass no x cs ds h k
theorem chooseUspl (m k : Nat) : ordChoose m k = chooseSpc m k := by
  induction m generalizing k with
  | zero => cases k <;> rfl
  | succ m ih => cases k <;> simp [ordChoose,chooseSpc,ih]
theorem singleUspl (a : Times) (hr : 0<r) (hs : s<n)
    (mass : ((List.range r).map a).sum = 2*n+s)
    (no : splitSpc n s ((List.range r).map a) = false) :
    (ordMatches n a (List.range r) s).length =
      factorial (r-1) * chooseSpc (s+r-1) (r-1) := by
  have ne : List.range r ≠ [] := List.ne_nil_of_mem (List.mem_range.mpr hr)
  have res' : res n ((List.range r).map a) = s := by
    rw [res,mass,Nat.mul_comm 2,Nat.mul_add_mod,Nat.mod_eq_of_lt hs]
  rw [ordMatches_size _ _ _ ne,nosplit_sumSpc _ _ _ _ hs mass no]
  simp only [ordWeight,List.length_map,List.length_range,res',chooseUspl,
    show s+(r-1) = s+r-1 by omega]
theorem baselineUspl (n r s : Nat) [NeZero n] (hr : 3 ≤ r) (hs : s<n)
    (a : Nat) (as : Block) (mem : a::as ∈ admSpc n r s)
    (no : splitSpc n s (a::as) = false) :
    placements as (arc (0 : Fin n) a) =
      (↑(factorial (r-1) * chooseSpc (s+r-1) (r-1)) : Int) := by
  obtain ⟨sz,mass,_⟩ := (admSpc_iff _ _ _ _).mp mem
  have p : 0<r := by omega
  have e := avd_read _ _ sz
  have t := (congrArg List.sum e).trans mass
  have u : splitSpc n s ((List.range r).map (avdRead (a::as))) = false := by rw [e,no]
  rw [anchoredUspl _ _ sz,match_countUspl _ p hs t u,singleUspl _ p hs t u]
end Circle
namespace Circle
theorem intAdd {α : Type} (l : List α) (f g : α → Nat) :
    sigma l (fun x => f x + g x) = sigma l f + sigma l g := by
  induction l <;> simp_all only [sigma,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] <;> omega
theorem intConst {α : Type} (l : List α) (u : Nat) :
    sigma l (fun _ => u) = l.length*u := by
  induction l <;> simp_all [sigma,Nat.succ_mul,Nat.add_comm]
theorem intSwap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    sigma xs (fun x => sigma ys (f x)) = sigma ys (fun y => sigma xs (fun x => f x y)) := by
  induction xs with
  | nil => change 0 = sigma ys (fun _ => 0); rw [intConst,Nat.mul_zero]
  | cons x xs ih =>
    change sigma ys (f x) + sigma xs _ =
      sigma ys (fun y => f x y + sigma xs (fun z => f z y))
    rw [ih,intAdd]
theorem intFlat {α β : Type} (xs : List α) (f : α → List β) (g : β → Nat) :
    sigma (xs.flatMap f) g = sigma xs (fun x => sigma (f x) g) := by
  induction xs <;> simp_all [sigma]
theorem intProd {α β γ : Type} (xs : List α) (ys : List β) (f : α → β → γ) (g : γ → Nat) :
    sigma (ordProduct xs ys f) g = sigma xs (fun x => sigma ys (fun y => g (f x y))) := by
  simp only [ordProduct,intFlat]
  simp only [sigma,List.map_map,Function.comp_def]
theorem intCongr {α : Type} {xs : List α} {f g : α → Nat} (h : ∀ x ∈ xs, f x = g x) :
    sigma xs f=sigma xs g := congrArg List.sum (List.map_congr_left h)
theorem intTimes {α : Type} (l : List α) (f : α → Nat) (u : Nat)
    (h : ∀ x ∈ l, f x=u) : sigma l f = l.length*u :=
  (intCongr (f:=f) (g:=fun _ => u) h).trans (intConst l u)
variable {n : Nat} [NeZero n]
def intHit (p q : Fin n × Nat) := (offsetYes p.1 q.1 p.2 q.2).toNat
def intPair (w v : Walks n) := sigma w (fun p => sigma v (intHit p))
def intOuter : List (OrdCycle n) → Nat
  | [] => 0
  | c::cs => sigma cs (fun d => intPair c.2 d.2) + intOuter cs
def intShift (t : Fin n) (p : Fin n × Nat) := (p.1+t,p.2)
theorem intTranslate (p q : Fin n × Nat) (h : p.2+q.2<n) :
    sigma (List.finRange n) (fun t => intHit p (intShift t q)) = p.2+q.2+1 := by
  have e (l : List (Fin n)) :
      (sigma l (fun t => intHit p (intShift t q)) : Int) =
      tot l (fun t => offsetYes p.1 (q.1+t) p.2 q.2) := by
    induction l with
    | nil => rfl
    | cons t l ih =>
      rw [tc]
      have non : 0 ≤ offsetYes p.1 (q.1+t) p.2 q.2 := by unfold offsetYes; split <;> omega
      simp only [sigma,List.map_cons,List.sum_cons,Int.natCast_add,intHit,intShift,
        Int.toNat_of_nonneg non] at ih ⊢
      rw [ih]
  exact Int.ofNat_inj.mp ((e _).trans (contact_translations _ _ _ _ h))
theorem intOneMove (p : Fin n × Nat) (v : Walks n) (h : p.2+span v<n) :
    sigma (List.finRange n) (fun t => sigma (v.map (intShift t)) (intHit p)) =
    (p.2+1)*v.length+span v := by
  induction v with
  | nil => change sigma (List.finRange n) (fun _ => 0)=_; rw [intConst,Nat.mul_zero]; simp [span]
  | cons q v ih =>
    rw [show span (q::v)=q.2+span v by simp [span]] at h ⊢
    have e (t : Fin n) : sigma ((q::v).map (intShift t)) (intHit p) =
        intHit p (intShift t q) + sigma (v.map (intShift t)) (intHit p) := by simp [sigma]
    simp only [e,intAdd,intTranslate p q (by omega),ih (by omega),List.length_cons,Nat.mul_succ]
    omega
theorem intPairMove (w v : Walks n) (h : span w + span v < n) :
    sigma (List.finRange n) (fun t => intPair w (v.map (intShift t))) =
      (w.length+span w)*v.length+w.length*span v := by
  induction w with
  | nil => change sigma (List.finRange n) (fun _ => 0)=_; rw [intConst,Nat.mul_zero]; simp [span]
  | cons p w ih =>
    rw [show span (p::w)=p.2+span w by simp [span]] at h ⊢
    have e (t : Fin n) : intPair (p::w) (v.map (intShift t)) =
        sigma (v.map (intShift t)) (intHit p) + intPair w (v.map (intShift t)) := by
      simp [intPair,sigma]
    simp only [e,intAdd,intOneMove p v (by omega),ih (by omega),List.length_cons,
      Nat.add_mul,Nat.one_mul]
    omega
theorem intMarch (a : Times) (xs gs : Block) (x t : Fin n) :
    ordMarch a xs gs (x+t) = (ordMarch a xs gs x).map (intShift t) := by
  induction xs generalizing gs x with
  | nil => rfl
  | cons i xs ih =>
    cases gs with
    | nil => rfl
    | cons g gs =>
      simp only [ordMarch,ordAdd_swap x t,ordAdd_swap (x+inv _) t,ih,List.map_cons]
      rfl
theorem intBuild (a : Times) (i : Nat) (ys gs : Block) (t : Fin n) :
    (ordBuild a i ys (t,gs)).2 = (ordBuild a i ys (0,gs)).2.map (intShift t) := by
  simp only [ordBuild,List.map_cons,intShift,Fin.zero_add]
  rw [comm t,intMarch]
def intKernel (n : Nat) (d k : Nat) (b : Block) :=
  (d+k)*b.length+d*res n b
theorem intCycle (w : Walks n) (a : Times) (b : Block) (ne : b ≠ [])
    (h : span w+res n (b.map a)<n) :
    sigma (ordCycles a (List.finRange n) b) (fun c => intPair w c.2) =
      ordWeight n (b.map a)*intKernel n w.length (span w) (b.map a) := by
  cases b with
  | nil => contradiction
  | cons i xs =>
    let us := ordAlloc xs.length (res n ((i::xs).map a))
    let K := intKernel n w.length (span w) ((i::xs).map a)
    have sw (ys : Block) (p : ys ∈ ordPerm xs) (gs : Block) (q : gs ∈ us) :
        sigma (List.finRange n) (fun t => intPair w (ordBuild a i ys (t,gs)).2) = K := by
      let v := (ordBuild a i ys ((0 : Fin n),gs)).2
      have st : v.map Prod.snd=gs := ordBuild_data _ _ _ _ _ _ _ p q
      have z := (ordAlloc_mem _ _ _).mp q
      have sv : span v=res n ((i::xs).map a) := by rw [span,st,z.2]
      have sz : v.length=((i::xs).map a).length := by
        have e := congrArg List.length st
        rw [List.length_map,z.1] at e
        rw [List.length_map,List.length_cons,e]
      have val := intPairMove w v (by rwa [sv])
      rw [sz,sv] at val
      apply Eq.trans _ val
      apply intCongr
      intro t _
      rw [intBuild]
    have wt : ordWeight n ((i::xs).map a) = (ordPerm xs).length*us.length := by
      simp only [ordWeight,List.length_map,List.length_cons,Nat.succ_sub_one,
        ordPerm_size,us,ordAlloc_size]
    rw [ordCycles,intProd,wt,Nat.mul_assoc]
    apply intTimes
    intro ys p
    rw [intProd,intSwap]
    exact intTimes _ _ _ (sw ys p)
theorem intBox {α β : Type} (X : List α) (Y : List β)
    (f : α → Nat) (g : β → Nat) (z : Nat) :
    z * sigma X (fun x => sigma Y (fun y => f x+g y)) =
      (z*sigma X f)*Y.length+X.length*(z*sigma Y g) := by
  simp only [intAdd,intConst,sigma_mul,Nat.mul_add]
  congr 1 <;> ac_rfl
theorem intAllCycles (a : Times) (bs : Blocks) (w : Walks n)
    (hb : ∀ b∈bs, b≠[]) (h : span w + sigma (bs.map (List.map a)) (res n)<n) :
    n * sigma (ordSets a (List.finRange n) bs)
      (fun cs => sigma cs (fun c => intPair w c.2)) =
    (ordSets a (List.finRange n) bs).length *
      sigma (bs.map (List.map a)) (intKernel n w.length (span w)) := by
  induction bs with
  | nil => simp [ordSets,sigma]
  | cons b bs ih =>
    have non := hb b (by simp)
    have hh : span w+(res n (b.map a)+sigma (bs.map (List.map a)) (res n))<n := h
    have tail := ih (fun c k => hb _ (by simp [k])) (by omega)
    let C := ordCycles a (List.finRange n) b
    let T := ordSets a (List.finRange n) bs
    let f (c : OrdCycle n) := intPair w c.2
    let K := intKernel n w.length (span w)
    have e : n*sigma C f=C.length*K (b.map a) := by
      unfold C f K
      rw [intCycle _ _ _ non (by omega),ordCycles_size _ _ _ non,List.length_finRange,Nat.mul_assoc]
    rw [ordSets,intProd,ordProduct_size]
    change n * sigma C (fun c => sigma T (fun cs => f c + sigma cs f)) =
      C.length*T.length * (K (b.map a) + sigma (bs.map (List.map a)) K)
    rw [intBox C T f (fun cs => sigma cs f),e,tail,Nat.mul_add]
    congr 1 <;> ac_rfl
theorem intSumSets (a : Times) (roots : List (Fin n)) (bs : Blocks)
    (hb : ∀ b∈bs, b≠[]) (h : sigma (bs.map (List.map a)) (res n)<n) :
    n * sigma (ordSets a roots bs) intOuter =
      (ordSets a roots bs).length * pairSum n (bs.map (List.map a)) := by
  induction bs generalizing roots with
  | nil => simp [ordSets,intOuter,pairSum,sigma]
  | cons b bs ih =>
    have nonempty (c) (k : c∈bs) := hb c (by simp [k])
    have hh : res n (b.map a)+sigma (bs.map (List.map a)) (res n)<n := h
    have tail := ih (List.finRange n) nonempty (by omega)
    let C := ordCycles a roots b
    let T := ordSets a (List.finRange n) bs
    let B := bs.map (List.map a)
    let K := sigma B (interaction n (b.map a))
    have e (c) (hc : c ∈ C) : n*sigma T (fun cs => intOuter (c::cs)) =
        T.length * (K+pairSum n B) := by
      have m := ordCycles_span _ _ _ _ hc
      obtain ⟨u,v⟩ := ordValid_shape _ _ _ _ ((ordCycles_iff _ _ _ _).mp hc).1
      have z : c.2.length = (b.map a).length := by rw [List.length_map,← v,u.length_eq]
      have t := intAllCycles a bs c.2 nonempty (by rwa [m])
      rw [m,z] at t
      simp only [intOuter,intAdd,Nat.mul_add]
      rw [t,tail]
      rfl
    rw [ordSets,intProd,ordProduct_size,← sigma_mul]
    exact (intTimes C _ _ e).trans (by rw [Nat.mul_assoc]; rfl)
theorem intSolutions (a : Times) (bs : Blocks) (s : Nat) (hs : s<n)
    (hb : ∀ b ∈ bs, b ≠ []) :
    sigma (ordSolutions n a bs s) intOuter =
      (unscaled n (ordWeight n) s (bs.map (List.map a))).2 := by
  by_cases h : sigma (bs.map (List.map a)) (res n) = s
  · cases bs with
    | nil => rw [ordSolutions,ite_eq_left h,unscaled,ite_eq_left h]; rfl
    | cons b bs =>
      have size := ordSolutions_size (n:=n) a (b::bs) s (by simp) hb
      rw [ordSolutions,ite_eq_left h,unscaled,ite_eq_left h] at size ⊢
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne n))
      rw [intSumSets _ _ _ hb (by rwa [h]),size]
      cases bs with
      | nil => simp [pairSum,sigma]
      | cons d bs =>
        simp only [List.map_cons,List.length_cons,Nat.succ_sub_one,Nat.pow_succ]
        ac_rfl
  · rw [ordSolutions,ite_eq_right h,unscaled,ite_eq_right h]
    rfl
theorem intMatches (a : Times) (xs : Block) (s : Nat) (hs : s<n) :
    sigma (ordMatches n a xs s) intOuter =
      (sumPairs (partitions (xs.map a).length (xs.map a))
        (unscaled n (ordWeight n) s)).2 := by
  rw [ordMatches,intFlat,List.length_map,← ordParts_map]
  unfold sumPairs
  simp only [sigma,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro bs h
  exact intSolutions _ _ _ hs (ordParts_shape _ _ _ h).2
def intSquare {α : Type} (xs : List α) (f : α → α → Nat) :=
  sigma xs (fun x => sigma xs (f x))
theorem intAppend {α : Type} (xs ys : List α) (f : α → α → Nat) :
    intSquare (xs ++ ys) f = intSquare xs f + intSquare ys f +
      sigma xs (fun i => sigma ys (fun j => f i j + f j i)) := by
  have ap (g : α → Nat) : sigma (xs++ys) g=sigma xs g+sigma ys g := by
    simp [sigma]
  simp only [intSquare,ap,intAdd]
  rw [intSwap ys xs f]
  omega
theorem intSquare_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (f : α → α → Nat) :
    intSquare xs f=intSquare ys f := by
  have a (g : α → Nat) : sigma xs g=sigma ys g := (p.map g).sum_nat
  simp only [intSquare,a]
theorem intSquare_map {α β : Type} (xs : List α) (f : β → β → Nat) (g : α → β) :
    intSquare (xs.map g) f = intSquare xs (fun x y => f (g x) (g y)) := by
  simp only [intSquare,sigma,List.map_map,Function.comp_def]
theorem intSquare_zero {α : Type} (xs : List α) (f : α → α → Nat)
    (z : ∀ i ∈ xs, ∀ j ∈ xs, f i j=0) : intSquare xs f=0 := by
  unfold intSquare
  rw [intTimes _ _ 0 (fun i hi => by rw [intTimes _ _ 0 (z _ hi),Nat.mul_zero]),Nat.mul_zero]
theorem intSquare_blocks (cs : List (OrdCycle n)) (f : Nat → Nat → Nat)
    (w : Nat → Fin n × Nat) (nd : (cs.flatMap Prod.fst).Nodup)
    (values : ∀ c∈cs, c.2=c.1.map w)
    (inside : ∀ c∈cs, ∀ i∈c.1, ∀ j∈c.1, f i j=0)
    (across : ∀ c∈cs, ∀ d∈cs, c≠d → ∀ i∈c.1, ∀ j∈d.1,
      f i j + f j i = intHit (w i) (w j)) :
    intSquare (cs.flatMap Prod.fst) f = intOuter cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons,List.nodup_append] at nd
    have tail := ih nd.2.1 (fun z h => values _ (by simp [h]))
      (fun z h => inside _ (by simp [h]))
      (fun z h t u => across _ (by simp [h]) _ (by simp [u]))
    rw [List.flatMap_cons,intAppend,intSquare_zero _ _ (inside _ (by simp)),tail,
      Nat.zero_add,intOuter,Nat.add_comm]
    apply congrArg (· + intOuter cs)
    simp only [intFlat]
    rw [intSwap]
    apply intCongr
    intro d hd
    rw [intPair,values c (by simp),values d (by simp [hd])]
    simp only [sigma,List.map_map,Function.comp_def]
    apply intCongr
    intro i hi
    apply intCongr
    intro j hj
    have ne : c≠d := by
      intro e
      subst d
      exact (nd.2.2 i hi _ (List.mem_flatMap.mpr ⟨c,hd,hi⟩)) rfl
    exact across c (by simp) d (by simp [hd]) ne i hi j hj
theorem intFlag_count {α : Type} (l : List α) (p : α → Bool) :
    sigma l (fun x => if p x then 1 else 0) = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.filter_cons]
    simp only [sigma,List.map_cons,List.sum_cons] at ih ⊢
    split <;> simp [ih,Nat.add_comm]
theorem intMark_count {α : Type} (xs : List α)
    (nd : xs.Nodup) (all : ∀ i, i∈xs) (p : α × α → Bool)
    (l : List (α × α)) (d : l.Nodup) (spec : ∀ t, t∈l ↔ p t = true) :
    intSquare xs (fun i j => if p (i,j) then 1 else 0) = l.length := by
  let q := ordProduct xs xs Prod.mk
  have n : q.Nodup := ordProduct_unique _ nd nd
    (fun _ _ _ _ _ _ _ _ eq => Prod.mk.inj eq)
  have h : (q.filter p).Perm l := by
    apply nodup_permSpl (n.filter _) d
    intro t
    have v : t ∈ q := (ordProduct_mem _ _ _ _).mpr ⟨t.1,all _,t.2,all _,rfl⟩
    simp only [List.mem_filter,v,true_and,spec]
  rw [← h.length_eq,← intFlag_count]
  exact (intProd xs xs Prod.mk (fun t => if p t then 1 else 0)).symm
variable {r : Nat}
theorem intMark_value (p : Fin r × Fin r → Bool) (m : matchingSpl r n)
    (spec : ∀ t, p t=true ↔ contactSpl m t ∧ externalSpl m t)
    (small : sigma (List.finRange r) m.2.2<n) (i j : Fin r)
    (u : ¬orbitSpl m.2.1 i j) (v : ¬orbitSpl m.2.1 j i) :
    (if p (i,j) then 1 else 0) + (if p (j,i) then 1 else 0) =
      intHit (m.1 i,m.2.2 i) (m.1 j,m.2.2 j) := by
  have ne : i ≠ j := fun eq => u (eq ▸ orbit_reflSpl _ i)
  have q := (pair_sumSpl (List.nodup_finRange r) (List.mem_finRange i)
    (List.mem_finRange j) ne m.2.2).1
  have e : meetsPool (m.1 j,m.2.2 j) (m.1 i,m.2.2 i) ↔
      meetsPool (m.1 i,m.2.2 i) (m.1 j,m.2.2 j) :=
    ⟨meet_reverseSpl _ _,meet_reverseSpl _ _⟩
  have a := offset_iff (m.1 i) (m.1 j) (m.2.2 i) (m.2.2 j) (by omega)
  simp only [spec,externalSpl,contactSpl,u,v,not_false_eq_true,and_true,
    e,a,intHit,offsetYes]
  split <;> split <;> split <;> simp_all <;> omega
open scoped Classical in
theorem intOuter_count (b : Nat → Fin r) (e : ∀ i : Fin r, b i.val=i)
    (m : matchingSpl r n) (small : sigma (List.finRange r) m.2.2<n)
    (cs : List (OrdCycle n)) (perm : (cs.flatMap Prod.fst).Perm (List.range r))
    (d : ordReads (ordF b m) (ordW b m) cs)
    (ts : List (Fin r × Fin r)) (spec : enumeratesSpl ts (contactSpl m)) :
    ((ts.filter (fun t => decide (externalSpl m t))).length) = intOuter cs := by
  let p (t : Fin r × Fin r) := decide (contactSpl m t ∧ externalSpl m t)
  have flag (t) : p t=true ↔ contactSpl m t ∧ externalSpl m t := by simp [p]
  have nd := perm.symm.nodup List.nodup_range
  have lt (k) (h : k ∈ cs.flatMap Prod.fst) := List.mem_range.mp (perm.mem_iff.mp h)
  have raw := intMark_count _ (List.nodup_finRange r) List.mem_finRange p
    (ts.filter fun t => decide (externalSpl m t)) (spec.1.filter _)
    (fun t => by simp only [List.mem_filter,spec.2,decide_eq_true_eq,flag])
  let f (i j : Nat) := if p (b i,b j) then 1 else 0
  have orig : intSquare (List.range r) f =
      intSquare (List.finRange r) (fun i j => if p (i,j) then 1 else 0) := by
    rw [← ordFinRange,intSquare_map]
    simp only [f,e]
  rw [← raw,← orig,← intSquare_perm perm]
  apply intSquare_blocks _ _ (ordW b m) nd (fun c h => (d _ h).2)
  · intro c hc i hi j hj
    have same := (ordOrbit b e m cs d nd lt c c hc hc i j hi hj).mpr rfl
    simp only [f,flag,externalSpl,same,not_true_eq_false,and_false,ite_false]
  · intro c hc z hz ne i hi j hj
    exact intMark_value p m flag small (b i) (b j)
      (fun h => ne ((ordOrbit b e m cs d nd lt c z hc hz i j hi hj).mp h))
      (fun h => ne ((ordOrbit b e m cs d nd lt z c hz hc j i hj hi).mp h).symm)
open scoped Classical in
theorem intD_exact (A : Fin r → Nat) (s : Nat) (hs : s<n) (anchor : Fin r)
    (ms : List (matchingSpl r n)) (cs : matchingSpl r n → List (Fin r × Fin r))
    (e : enumeratesSpl ms (admissibleSpl A s anchor))
    (h : ∀ m ∈ ms, enumeratesSpl (cs m) (contactSpl m)) :
    sigma ms (fun m => ((cs m).filter (fun t => decide (externalSpl m t))).length) =
      (sumPairs (partitions r ((List.finRange r).map A)) (unscaled n (ordWeight n) s)).2 := by
  have hr : 0<r := Nat.lt_of_le_of_lt (Nat.zero_le _) anchor.isLt
  let j : Fin r := ⟨0,hr⟩
  let b (i : Nat) := if h : i < r then (⟨i,h⟩ : Fin r) else j
  have bv (i : Fin r) : b i.val=i := by simp [b,i.isLt]
  have g := ordReanchor_enum A anchor j ms e
  obtain ⟨T,perm,d⟩ := ordFin_perm hr A hs _ g b bv
  have lift : (List.range r).map (A ∘ b) = (List.finRange r).map A := by
    rw [← ordFinRange]
    simp only [List.map_map,Function.comp_def,bv]
  have full := intMatches (A ∘ b) (List.range r) s hs
  rw [lift,List.length_map,List.length_finRange] at full
  have changeOfIndex : sigma ms (fun m => intOuter (T (ordReanchor j m))) =
      sigma (ordMatches n (A ∘ b) (List.range r) s) intOuter := by
    simpa only [sigma,List.map_map,Function.comp_def] using (perm.map intOuter).sum_nat
  rw [← full,← changeOfIndex]
  apply intCongr
  intro m hm
  let u := ordReanchor j m
  have v : u ∈ ms.map (ordReanchor j) := List.mem_map.mpr ⟨_,hm,rfl⟩
  have w := perm.mem_iff.mp (List.mem_map.mpr ⟨_,v,rfl⟩)
  have small : sigma (List.finRange r) u.2.2<n :=
    Nat.lt_of_le_of_lt (Nat.le_of_eq ((g.2 _).mp v).2.2.1) hs
  have spec : enumeratesSpl (cs m) (contactSpl u) :=
    ⟨(h _ hm).1,fun t => ((h _ hm).2 t).trans (ordReanchor_contact j m t).symm⟩
  exact intOuter_count b bv u small (T u) (ordMatches_shape _ _ _ hs _ w).1 (d u v) _ spec
theorem intMarked_exact (A : Fin r → Nat) (s : Nat) (hs : s<n) (anchor : Fin r)
    (ms : List (matchingSpl r n)) (cs : matchingSpl r n → List (Fin r × Fin r))
    (e : enumeratesSpl ms (admissibleSpl A s anchor))
    (h : ∀ m ∈ ms, enumeratesSpl (cs m) (contactSpl m)) :
    sigma ms (fun m => (cs m).length) =
      2 * (sumPairs (partitions r ((List.finRange r).map A)) (unscaled n (ordWeight n) s)).2 := by
  rw [double_countSpl _ _ hs _ _ _ e h,intD_exact _ _ hs _ _ _ e h]
end Circle
namespace Circle
variable {α β : Type} {r n : Nat}
theorem assignFib [DecidableEq α] (l : List α) (nd : l.Nodup) (k : List β) (b : β)
    (e : l.length=k.length) : ∃ f : α → β, l.map f=k := by
  induction l generalizing k with
  | nil => cases k <;> first | exact ⟨fun _ => b,rfl⟩ | contradiction
  | cons x l ih =>
    cases k with
    | nil => contradiction
    | cons y k =>
      obtain ⟨a,c⟩ := List.nodup_cons.mp nd
      obtain ⟨f,h⟩ := ih c k (Nat.succ.inj e)
      let g := fun z => if z=x then y else f z
      have t : l.map g=l.map f :=
        List.map_congr_left (fun z hz => by simp [g,show z≠x from fun r => a (r ▸ hz)])
      exact ⟨g,by rw [List.map_cons,t,h]; simp [g]⟩
theorem pointFib {l : List α} {f g : α → β} (h : l.map f=l.map g)
    (x : α) (m : x ∈ l) : f x=g x := by
  induction l with
  | nil => contradiction
  | cons y l ih =>
    obtain ⟨a,b⟩ := List.cons.inj h
    rcases List.mem_cons.mp m with rfl|k
    · exact a
    · exact ih b k
def drawFib (x : Fin r → Fin n) (g : Fin r → Nat) (l : List (Fin r)) : Walks n :=
  l.map (fun i => (x i,g i))
theorem draw_dataFib (x : Fin r → Fin n) (g : Fin r → Nat) (l : List (Fin r)) :
    (drawFib x g l).map Prod.fst=l.map x ∧ span (drawFib x g l)=sigma l g := by
  simp [drawFib,span,sigma,Function.comp_def]
theorem lengthsFib (x : Fin r → Fin n) (l : List (Fin r)) (nd : l.Nodup)
    (w : Walks n) (e : w.map Prod.fst=l.map x) : ∃ g, w=drawFib x g l := by
  have sz := congrArg List.length e
  simp only [List.length_map] at sz
  obtain ⟨g,f⟩ := assignFib l nd (w.map Prod.snd) 0 (by simp [sz])
  refine ⟨g,?_⟩
  clear nd
  induction l generalizing w with
  | nil =>
    exact List.length_eq_zero_iff.mp sz
  | cons i l ih =>
    cases w with
    | nil => contradiction
    | cons z w =>
      obtain ⟨a,b⟩ := List.cons.inj e
      obtain ⟨c,d⟩ := List.cons.inj f
      exact congr (congrArg List.cons (Prod.ext a c.symm)) (ih _ b (Nat.succ.inj sz) d)
variable [NeZero n]
def endFib (x : Fin r → Fin n) (A : Fin r → Nat) (i : Fin r) := x i+Fin.ofNat n (A i)
def successFib (A : Fin r → Nat) (anchor : Fin r) (x : Fin r → Fin n) :=
  x anchor=0 ∧ ∀ v, 2 ≤ visits (drawFib x A (List.finRange r)) v
theorem endsFib (x : Fin r → Fin n) (g : Fin r → Nat) (l : List (Fin r)) :
    ends (drawFib x g l)=l.map (endFib x g) := by
  simp [ends,drawFib,Function.comp_def,endFib]
theorem decodeFib (A : Fin r → Nat) (s : Nat) (anchor : Fin r) (x : Fin r → Fin n)
    (a : x anchor=0) (l y : List (Fin r)) (u : l.Perm (List.finRange r))
    (v : y.Perm (List.finRange r)) (w : Walks n)
    (st : w.map Prod.fst=y.map x) (en : ends w=l.map (endFib x A)) (sl : span w=s) :
    ∃ p g, admissibleSpl A s anchor (x,p,g) ∧ l.map p=y := by
  obtain ⟨p,h⟩ := assignFib l ((List.nodup_finRange r).perm u.symm) y anchor
    (u.length_eq.trans v.length_eq.symm)
  obtain ⟨g,rfl⟩ := lengthsFib x y ((List.nodup_finRange r).perm v.symm) _ st
  rw [endsFib,← h,List.map_map] at en
  rw [(draw_dataFib _ _ _).2] at sl
  refine ⟨p,g,⟨a,?_,((v.map g).sum_nat).symm.trans sl,?_⟩,h⟩
  · exact (u.symm.map p).trans (h.symm ▸ v)
  · intro z
    exact (pointFib en z (u.mem_iff.mpr (List.mem_finRange _))).symm
theorem encodeFib (A : Fin r → Nat) (s : Nat) (anchor : Fin r) (x : Fin r → Fin n)
    (p : Fin r → Fin r) (g : Fin r → Nat) (m : admissibleSpl A s anchor (x,p,g))
    (l : List (Fin r)) (u : l.Perm (List.finRange r)) :
    let y := l.map p
    y.Perm (List.finRange r) ∧ ends (drawFib x g y)=l.map (endFib x A) ∧
      span (drawFib x g y)=s := by
  intro y
  obtain ⟨_,h,k,t⟩ := m
  have b : y.Perm (List.finRange r) := (u.map p).trans h
  refine ⟨b,?_,(draw_dataFib _ _ _).2.trans (((b.map g).sum_nat).trans k)⟩
  rw [endsFib,show y=l.map p from rfl,List.map_map]
  exact List.map_congr_left (fun z _ => (t z).symm)
theorem success_iffFib (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (massA : sigma (List.finRange r) A=2*n+s) (anchor : Fin r) (x : Fin r → Fin n) :
    successFib A anchor x ↔ ∃ p g, admissibleSpl A s anchor (x,p,g) := by
  let U := List.finRange r
  have e := slack_matching (drawFib x A U) s ((draw_dataFib _ _ _).2.trans massA) hs
  unfold successFib
  rw [e]
  constructor
  · rintro ⟨a,w,h,b,c⟩
    rw [(draw_dataFib _ _ _).1] at h
    obtain ⟨g,rfl⟩ := lengthsFib x U (List.nodup_finRange _) w h
    rw [endsFib,endsFib] at b
    obtain ⟨y,v,t⟩ := perm_liftD _ _ _ b
    have k : span (drawFib x g y)=s :=
      (span_permD _ _ (v.map _)).trans c
    obtain ⟨p,f,u,_⟩ := decodeFib A s anchor x a U y (.refl _) v (drawFib x g y)
      (draw_dataFib _ _ _).1 ((endsFib _ _ _).trans t) k
    exact ⟨p,f,u⟩
  · rintro ⟨p,g,u⟩
    obtain ⟨v,b,c⟩ := encodeFib _ _ _ _ _ _ u U (.refl _)
    have k := v.map (fun i => (x i,g i))
    refine ⟨u.1,drawFib x g U,by rw [(draw_dataFib _ _ _).1,(draw_dataFib _ _ _).1],
      ?_,(span_permD _ _ k.symm).trans c⟩
    rw [endsFib x A,← b]
    exact k.symm.map _
theorem place_listFib (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (massA : sigma (List.finRange r) A=2*n+s) (anchor : Fin r) :
    ∃ xs : List (Fin r → Fin n), enumeratesSpl xs (successFib A anchor) := by
  obtain ⟨ms,_,e⟩ := matches_listSpl (n:=n) A s anchor
  apply select_listSpl (ms.map Prod.fst)
  intro x h
  obtain ⟨p,g,t⟩ := (success_iffFib A s hs massA anchor x).mp h
  exact List.mem_map.mpr ⟨(x,p,g),(e _).mpr t,rfl⟩
def orderFib (i j : Fin r) := if i<j then (i,j) else (j,i)
omit [NeZero n] in
theorem order_injFib (i j k : Fin r) (h : orderFib i j=orderFib i k) : j=k := by
  unfold orderFib at h
  split at h <;> split at h <;> simp only [Prod.mk.injEq] at h <;> grind
open scoped Classical in
noncomputable def pairsFib (x : Fin r → Fin n) (g : Fin r → Nat) :
    List (Fin r) → List (Fin r × Fin r)
  | [] => []
  | i::l => ((l.filter (fun j => decide (meetsPool (x i,g i) (x j,g j)))).map
      (orderFib i)) ++ pairsFib x g l
theorem pairs_okFib (x : Fin r → Fin n) (p : Fin r → Fin r) (g : Fin r → Nat)
    (l : List (Fin r)) (nd : l.Nodup) :
    enumeratesSpl (pairsFib x g l) (fun t => t.1∈l ∧ t.2∈l ∧ contactSpl (x,p,g) t) := by
  classical
  induction l with
  | nil => exact ⟨by simp [pairsFib],fun _ => by simp [pairsFib]⟩
  | cons i l ih =>
    obtain ⟨e,d⟩ := List.nodup_cons.mp nd
    obtain ⟨a,b⟩ := ih d
    rw [pairsFib]
    constructor
    · rw [List.nodup_append]
      refine ⟨nodup_mapSpl (d.filter _) _ (order_injFib i),a,?_⟩
      intro t h u k q
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      subst u
      have f := (b _).mp k
      unfold orderFib at f
      split at f
      · exact e f.1
      · exact e f.2.1
    · rintro ⟨j,k⟩
      simp only [List.mem_append,List.mem_map,List.mem_filter,decide_eq_true_eq,b,List.mem_cons]
      constructor
      · rintro (⟨w,⟨hw,m⟩,t⟩|⟨h,k,u⟩)
        · have v : i≠w := fun z => e (z.symm ▸ hw)
          unfold orderFib at t
          split at t
          · rename_i r
            cases t
            exact ⟨.inl rfl,.inr hw,r,m⟩
          · rename_i r
            cases t
            exact ⟨.inr hw,.inl rfl,show j < i by omega,meet_reverseSpl _ _ m⟩
        · exact ⟨.inr h,.inr k,u⟩
      · rintro ⟨u,v,h,t⟩
        change j<k at h
        rcases u with rfl|u
        · exact .inl ⟨k,⟨v.resolve_left (Fin.ne_of_lt h).symm,t⟩,by simp [orderFib,h]⟩
        rcases v with rfl|v
        · exact .inl ⟨j,⟨u,meet_reverseSpl _ _ t⟩,by simp [orderFib,show ¬k<j by omega]⟩
        exact .inr ⟨u,v,h,t⟩
theorem pairs_sizeFib (x : Fin r → Fin n) (g : Fin r → Nat)
    (l : List (Fin r)) (nd : l.Nodup) (sl : sigma (List.finRange r) g<n) :
    (pairsFib x g l).length=totalMeet (drawFib x g l) := by
  classical
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨e,d⟩ := List.nodup_cons.mp nd
    have t (j) (h : j∈l) : g i+g j<n := by
      have m := (pair_sumSpl (List.nodup_finRange r) (List.mem_finRange i)
        (List.mem_finRange j) (fun v => e (v.symm ▸ h)) g).1
      omega
    rw [pairsFib,List.length_append,List.length_map,ih d]
    change _ = (meetList (x i,g i) (drawFib x g l)).length+totalMeet (drawFib x g l)
    unfold meetList drawFib
    rw [List.filter_map,List.length_map]
    congr 2
    apply List.filter_congr
    intro j h
    simp [offsetYes,offset_iff _ _ _ _ (t j h)]
    split <;> simp_all
theorem contact_sizeFib (x : Fin r → Fin n) (p : Fin r → Fin r) (g : Fin r → Nat)
    (l : List (Fin r)) (v : l.Perm (List.finRange r)) (sl : sigma (List.finRange r) g<n)
    (c : List (Fin r × Fin r)) (h : enumeratesSpl c (contactSpl (x,p,g))) :
    c.length=totalMeet (drawFib x g l) := by
  have d := (List.nodup_finRange r).perm v.symm
  obtain ⟨a,b⟩ := pairs_okFib x p g l d
  have u (i : Fin r) : i∈l := v.mem_iff.mpr (List.mem_finRange _)
  rw [← pairs_sizeFib _ _ _ d sl]
  exact (nodup_permSpl h.1 a (fun t => by rw [h.2,b]; simp only [u,true_and])).length_eq
theorem sortedFib (B : Fin r → Fin n) (c : Fin n) :
    ∃ l : List (Fin r), l.Perm (List.finRange r) ∧ orderedD ((l.map B).map (clk c)) := by
  let le := fun i j => decide (clk c (B i) ≤ clk c (B j))
  refine ⟨_,List.mergeSort_perm (List.finRange r) le,?_⟩
  unfold orderedD
  rw [List.pairwise_map,List.pairwise_map]
  have h := List.pairwise_mergeSort (le:=le) (by simp [le]; intros; omega)
    (by simp [le]; intros; omega) (List.finRange r)
  exact h.imp (fun e => of_decide_eq_true e)
def codeFib (l : List (Fin r)) (m : matchingSpl r n) := (l.map m.2.1).map Fin.val
theorem code_injFib (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (anchor : Fin r) (x : Fin r → Fin n) (l : List (Fin r)) (u : l.Perm (List.finRange r))
    (m k : matchingSpl r n) (a : m.1=x ∧ admissibleSpl A s anchor m)
    (b : k.1=x ∧ admissibleSpl A s anchor k) (e : codeFib l m=codeFib l k) : m=k := by
  obtain ⟨x',p,g⟩ := m
  obtain ⟨x'',q,f⟩ := k
  change x'=x ∧ _ at a
  change x''=x ∧ _ at b
  obtain ⟨rfl,a⟩ := a
  obtain ⟨rfl,b⟩ := b
  have z : l.map p=l.map q := (List.map_inj_right (fun _ _ t => Fin.ext t)).mp e
  have h : p=q := funext (fun i => pointFib z i (u.mem_iff.mpr (List.mem_finRange _)))
  subst q
  have small (j : Fin r) (d : Fin r → Nat) (t : sigma (List.finRange r) d=s) : d j<n := by
    have k : d j≤sigma (List.finRange r) d :=
      unit_le_mass _ _ (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)
    omega
  have t : g=f := by
    funext j
    have perm : ((List.finRange r).map p).Perm (List.finRange r) := a.2.1
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (perm.mem_iff.mpr (List.mem_finRange j))
    have d := (a.2.2.2 i).symm.trans (b.2.2.2 i)
    have w := congrArg (clk (x'' (p i))) d
    rw [clk_step,clk_step,show clk (x'' (p i)) (x'' (p i))=0 by simp [clk],
      Nat.zero_add,Nat.zero_add,Nat.mod_eq_of_lt (small _ _ a.2.2.1),
      Nat.mod_eq_of_lt (small _ _ b.2.2.1)] at w
    exact w
  rw [t]
def extendFib (x : Fin r → Fin n) (i : Nat) := if h : i<r then x ⟨i,h⟩ else 0
theorem labelsFib (x : Fin r → Fin n) (l : List (Fin r)) :
    (l.map Fin.val).map (extendFib x)=l.map x := by
  simp [List.map_map,extendFib,Function.comp_def]
theorem vacancyFib (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (anchor : Fin r) (x : Fin r → Fin n) (ok : ∃ p g, admissibleSpl A s anchor (x,p,g)) :
    ∃ c : Fin n, ∀ (p : Fin r → Fin r) (g : Fin r → Nat),
      admissibleSpl A s anchor (x,p,g) → ∀ l : List (Fin r), l.Perm (List.finRange r) →
      ∀ t ∈ drawFib x g (l.map p), clk c t.1 + t.2<n := by
  obtain ⟨p,g,m⟩ := ok
  let U := List.finRange r
  obtain ⟨u,v,z⟩ := encodeFib _ _ _ _ _ _ m U (.refl _)
  obtain ⟨c,h⟩ := vacantD (drawFib x g (U.map p)) (by omega)
  refine ⟨c,?_⟩
  intro q f a l e
  obtain ⟨b,d,k⟩ := encodeFib _ _ _ _ _ _ a l e
  have t : visits (drawFib x f (l.map q))=visits (drawFib x g (U.map p)) := by
    apply same_flow _ _ (by rw [visits_mass,visits_mass,k,z])
    intro i
    rw [visits_flow,visits_flow,(draw_dataFib _ _ _).1,(draw_dataFib _ _ _).1,d,v,
      ticks_perm ((b.trans u.symm).map x),ticks_perm (e.map _)]
  exact unwrap_list _ _ (by rwa [t])
theorem readsFib (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (anchor : Fin r) (x : Fin r → Fin n) (p : Fin r → Fin r) (g : Fin r → Nat)
    (m : admissibleSpl A s anchor (x,p,g)) (l : List (Fin r)) (u : l.Perm (List.finRange r))
    (c : Fin n) (d : ∀ t ∈ drawFib x g (l.map p), clk c t.1+t.2<n)
    (o : orderedD ((l.map (endFib x A)).map (clk c)))
    (cs : List (Fin r × Fin r)) (e : enumeratesSpl cs (contactSpl (x,p,g))) :
    let a := clk c ∘ extendFib x
    let xs := (List.finRange r).map Fin.val
    let ts := (l.map (endFib x A)).map (clk c)
    let ys := codeFib l (x,p,g)
    ys ∈ schedules a xs ts ∧ cs.length=(rooms a xs 0 ts).sum ∧
    sigma xs a+s=ts.sum := by
  intro a xs ts ys
  obtain ⟨v,b,k⟩ := encodeFib _ _ _ _ _ _ m l u
  have f : (drawFib x g (l.map p)).map Prod.fst=ys.map (extendFib x) :=
    (draw_dataFib _ _ _).1.trans (labelsFib _ _).symm
  have w := unwrap_record _ c _ _ f d
  rw [b] at w
  obtain ⟨z,h,q⟩ := walk_totalD _ _ _ _ w
  have y : ys.Perm xs := v.map Fin.val
  have sz : xs.length=ts.length := y.length_eq.symm.trans q
  have t := (schedule_iff _ _ _ _ sz).mpr ⟨y,h⟩
  have sl : sigma (List.finRange r) g<n := by rw [show sigma (List.finRange r) g=s from m.2.2.1]; exact hs
  refine ⟨t,?_,?_⟩
  · rw [contact_sizeFib x p g _ v sl _ e,contact_index c _ _ _ (by omega) f d (by rwa [b]),b]
    exact schedule_contacts _ _ _ _ o sz t
  · change sigma ys a+span (drawFib x g (l.map p))=ts.sum at z
    rw [k] at z
    exact (congrArg (fun j => j+s) ((y.map a).sum_nat.symm)).trans z
theorem schedule_liftFib (A : Fin r → Nat) (s : Nat)
    (anchor : Fin r) (x : Fin r → Fin n) (a : x anchor=0)
    (l : List (Fin r)) (u : l.Perm (List.finRange r)) (c : Fin n)
    (cost : sigma ((List.finRange r).map Fin.val) (clk c ∘ extendFib x)+s=
      ((l.map (endFib x A)).map (clk c)).sum)
    (ys : List Nat) (h : ys ∈ schedules (clk c ∘ extendFib x)
      ((List.finRange r).map Fin.val) ((l.map (endFib x A)).map (clk c))) :
    ∃ m : matchingSpl r n, (m.1=x ∧ admissibleSpl A s anchor m) ∧ codeFib l m=ys := by
  have sz : ((List.finRange r).map Fin.val).length=((l.map (endFib x A)).map (clk c)).length :=
    by simp [u.length_eq]
  obtain ⟨p,b⟩ := (schedule_iff _ _ _ _ sz).mp h
  obtain ⟨w,z,t,k⟩ := timeline _ _ _ _ b
  rw [(p.map _).sum_nat] at k
  unfold sigma at cost
  have v : span w=s := by omega
  obtain ⟨y,m,rfl⟩ := perm_liftD _ _ _ p.symm
  rw [labelsFib] at z
  obtain ⟨q,g,d,e⟩ := decodeFib A s anchor x a l y u m w z t v
  exact ⟨(x,q,g),⟨rfl,d⟩,by simp only [codeFib,e]⟩
theorem pool_fibreFib (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (anchor : Fin r) (x : Fin r → Fin n) (ok : ∃ p g, admissibleSpl A s anchor (x,p,g))
    (ms : List (matchingSpl r n))
    (e : enumeratesSpl ms (fun m => m.1=x ∧ admissibleSpl A s anchor m)) :
    ∃ l : List Nat, ms.length=multiplicity l ∧
      ∀ m∈ms, ∀ cs, enumeratesSpl cs (contactSpl m) → cs.length=l.sum := by
  obtain ⟨c,d⟩ := vacancyFib A s hs anchor x ok
  obtain ⟨l,u,o⟩ := sortedFib (endFib x A) c
  obtain ⟨p,g,m⟩ := ok
  obtain ⟨cs,h⟩ := contacts_listSpl (x,p,g)
  obtain ⟨t,_,cost⟩ := readsFib A s hs anchor x p g m l u c (d _ _ m l u) o cs h
  let a := clk c ∘ extendFib x
  let xs := (List.finRange r).map Fin.val
  let ts := (l.map (endFib x A)).map (clk c)
  have k : (ms.map (codeFib l)).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ e.1
    intro v w hv hw ne z
    exact ne (code_injFib A s hs anchor x l u v w ((e.2 v).mp hv) ((e.2 w).mp hw) z)
  have bij : (ms.map (codeFib l)).Perm (schedules a xs ts) := by
    have nd := nodup_mapSpl (List.nodup_finRange r) Fin.val (fun _ _ t => Fin.ext t)
    refine nodup_permSpl k (schedule_nodup _ _ _ nd) ?_
    intro ys
    constructor
    · intro b
      obtain ⟨⟨y,q,f⟩,j,rfl⟩ := List.mem_map.mp b
      have v : y=x ∧ admissibleSpl A s anchor (y,q,f) := (e.2 _).mp j
      obtain ⟨rfl,v⟩ := v
      obtain ⟨b',z⟩ := contacts_listSpl (y,q,f)
      exact (readsFib _ _ hs _ _ _ _ v l u c (d _ _ v l u) o b' z).1
    · intro b
      obtain ⟨v,z,f⟩ := schedule_liftFib A s anchor x m.1 l u c cost ys b
      exact List.mem_map.mpr ⟨v,(e.2 v).mpr z,f⟩
  refine ⟨rooms a xs 0 ts,?_,?_⟩
  · have z := bij.length_eq
    rw [List.length_map] at z
    exact z.trans (schedule_size _ _ _ o (schedule_prefix _ _ _ _ o t))
  · rintro ⟨y,q,f⟩ j b z
    have v : y=x ∧ admissibleSpl A s anchor (y,q,f) := (e.2 _).mp j
    obtain ⟨rfl,v⟩ := v
    exact (readsFib _ _ hs _ _ _ _ v l u c (d _ _ v l u) o b z).2.1
omit [NeZero n] in
theorem mult_posFib (l : List Nat) : 0<multiplicity l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons x l ih => exact Nat.mul_pos (Nat.succ_pos x) ih
omit [NeZero n] in
theorem mult_zeroFib (l : List Nat) : multiplicity l=1 ↔ l.sum=0 := by
  induction l with
  | nil => simp [multiplicity]
  | cons x l ih =>
    change (x+1)*multiplicity l=1 ↔ x+l.sum=0
    have p := mult_posFib l
    have b := Nat.mul_le_mul_left x p
    rw [Nat.add_mul,Nat.one_mul]
    rw [Nat.mul_one] at b
    by_cases h : x=0
    · simpa [h] using ih
    · omega
omit [NeZero n] in
theorem sigma_constFib (l : List α) (f : α → Nat) (c : Nat)
    (h : ∀ x∈l, f x=c) : sigma l f=l.length*c := by
  induction l with
  | nil => simp [sigma]
  | cons x l ih =>
    rw [show sigma (x::l) f=f x+sigma l f from rfl,h _ List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),List.length_cons,Nat.succ_mul,Nat.add_comm]
omit [NeZero n] in
theorem productsFib (l : List α) (f : α → Nat) (ds : List Nat)
    (h : l.length=multiplicity ds) (u : ∀ x∈l, f x=ds.sum) :
    1≤l.length ∧ 2*l.length ≤ 2+sigma l f ∧
    (1=l.length ↔ ∀ x∈l, f x=0) ∧ (2*l.length = 2+sigma l f ↔ ∀ x∈l, f x≤1) := by
  have p := mult_posFib ds
  have nn := List.length_pos_iff.mp (show 0<l.length by omega)
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil l nn
  rw [sigma_constFib l f _ u,h]
  obtain ⟨a,b⟩ := contact_bound ds
  have v := mult_zeroFib ds
  refine ⟨p,by omega,⟨fun e z hz => (u _ hz).trans (v.mp e.symm),?_⟩,⟨?_,?_⟩⟩
  · intro t
    exact (v.mpr ((u _ hx).symm.trans (t x hx))).symm
  · intro e z hz
    rw [u z hz]
    exact b.mp (by omega)
  · intro t
    have k := b.mpr (by rw [← u x hx]; exact t _ hx)
    omega
omit [NeZero n] in
theorem partitionFib (xs : List α) (ms : List β) (p : β → α)
    (f : α → List β) (dx : xs.Nodup) (dm : ms.Nodup)
    (full : ∀ m ∈ ms, p m ∈ xs)
    (parts : ∀ x∈xs, enumeratesSpl (f x) (fun m => m∈ms ∧ p m=x)) :
    (xs.flatMap f).Perm ms := by
  have d : (xs.flatMap f).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun x hx => (parts x hx).1,List.Pairwise.imp_of_mem ?_ dx⟩
    intro x y hx hy ne a ha b hb e
    subst b
    exact ne ((((parts x hx).2 _).mp ha).2.symm.trans (((parts y hy).2 _).mp hb).2)
  refine nodup_permSpl d dm ?_
  intro m
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨x,h,u⟩
    exact (((parts x h).2 _).mp u).1
  · intro h
    exact ⟨p m,full m h,((parts _ (full m h)).2 _).mpr ⟨h,rfl⟩⟩
omit [NeZero n] in
theorem aggregateFib (xs : List α) (f : α → List β) (k : β → Nat)
    (h : ∀ x∈xs, ∃ ds : List Nat, (f x).length=multiplicity ds ∧
      ∀ m∈f x, k m=ds.sum) :
    let ms := xs.flatMap f
    xs.length ≤ ms.length ∧ 2*ms.length ≤ 2*xs.length+sigma ms k ∧
    (xs.length=ms.length ↔ ∀ m∈ms, k m=0) ∧
    (2*ms.length=2*xs.length+sigma ms k ↔ ∀ m∈ms, k m≤1) := by
  induction xs with
  | nil => simp [sigma]
  | cons x xs ih =>
    obtain ⟨ds,u,v⟩ := h x List.mem_cons_self
    obtain ⟨p,q,r,t⟩ := productsFib _ k _ u v
    obtain ⟨a,b,c,d⟩ := ih (fun y hy => h _ (List.mem_cons_of_mem _ hy))
    have app (l u : List β) (P : β → Prop) :
        (∀ m∈l++u, P m) ↔ (∀ m∈l, P m) ∧ (∀ m∈u, P m) := by simp; grind
    have s (l u : List β) : sigma (l++u) k=sigma l k+sigma u k := by simp [sigma]
    dsimp only
    rw [List.flatMap_cons,List.length_append,List.length_cons,s,app,app,← r,← c,← t,← d]
    omega
theorem decomposeFib (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (massA : sigma (List.finRange r) A=2*n+s) (anchor : Fin r)
    (xs : List (Fin r → Fin n)) (ms : List (matchingSpl r n))
    (cs : matchingSpl r n → List (Fin r × Fin r))
    (dx : enumeratesSpl xs (successFib A anchor))
    (dm : enumeratesSpl ms (admissibleSpl A s anchor))
    (dc : ∀ m∈ms, enumeratesSpl (cs m) (contactSpl m)) :
    ∃ f : (Fin r → Fin n) → List (matchingSpl r n), (xs.flatMap f).Perm ms ∧
      ∀ x∈xs, enumeratesSpl (f x) (fun m => m.1=x ∧ admissibleSpl A s anchor m) ∧
      ∃ ds : List Nat, (f x).length=multiplicity ds ∧ ∀ m∈f x, (cs m).length=ds.sum := by
  classical
  let f := fun x => ms.filter (fun m => decide (m.1=x))
  have e (x) : enumeratesSpl (f x) (fun m => m.1=x ∧ admissibleSpl A s anchor m) := by
    refine ⟨dm.1.filter _,?_⟩
    intro m
    simp only [f,List.mem_filter,decide_eq_true_eq,dm.2,and_comm]
  have full (m : matchingSpl r n) (h : m∈ms) : m.1∈xs := by
    apply (dx.2 _).mpr
    apply (success_iffFib A s hs massA anchor _).mpr
    exact ⟨m.2.1,m.2.2,(dm.2 _).mp h⟩
  refine ⟨f,partitionFib xs ms Prod.fst f dx.1 dm.1 full ?_,?_⟩
  · exact fun x _ => ⟨dm.1.filter _,fun m => by simp [f]⟩
  intro x hx
  have u := (success_iffFib A s hs massA anchor x).mp ((dx.2 _).mp hx)
  obtain ⟨ds,a,b⟩ := pool_fibreFib A s hs anchor x u (f x) (e x)
  refine ⟨e x,ds,a,?_⟩
  intro m h
  exact b m h (cs m) (dc m (List.mem_filter.mp h).1)
open scoped Classical in
noncomputable def externalCountFib (ms : List (matchingSpl r n))
    (cs : matchingSpl r n → List (Fin r × Fin r)) :=
  sigma ms (fun m => ((cs m).filter (fun t => decide (externalSpl m t))).length)
theorem boundsFib (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (massA : sigma (List.finRange r) A=2*n+s) (anchor : Fin r)
    (xs : List (Fin r → Fin n)) (ms : List (matchingSpl r n))
    (cs : matchingSpl r n → List (Fin r × Fin r))
    (dx : enumeratesSpl xs (successFib A anchor))
    (dm : enumeratesSpl ms (admissibleSpl A s anchor))
    (dc : ∀ m∈ms, enumeratesSpl (cs m) (contactSpl m)) :
    let N := xs.length
    let M := ms.length
    let D := externalCountFib ms cs
    M≤N+D ∧ N≤M ∧
    (N=M ↔ ∀ m∈ms, (cs m).length=0) ∧
    (M=N+D ↔ ∀ m∈ms, (cs m).length≤1) := by
  intro N M D
  obtain ⟨f,h,z⟩ := decomposeFib A s hs massA anchor xs ms cs dx dm dc
  let k := fun m => (cs m).length
  have q := aggregateFib xs f k (fun x hx => (z x hx).2)
  have b : sigma (xs.flatMap f) k=2*D :=
    (h.map k).sum_nat.trans (double_countSpl A s hs anchor ms cs dm dc)
  dsimp only at q
  rw [b,h.length_eq] at q
  obtain ⟨a,u,v,w⟩ := q
  have eq (P : matchingSpl r n → Prop) :
      (∀ m∈ms, P m) ↔ (∀ m∈xs.flatMap f, P m) :=
    ⟨fun t m e => t m (h.mem_iff.mp e),fun t m e => t m (h.mem_iff.mpr e)⟩
  refine ⟨by unfold M N; omega,a,?_,?_⟩
  · exact v.trans (eq _).symm
  · exact (show M=N+D ↔ 2*ms.length=2*xs.length+2*D by unfold M N; omega).trans
      (w.trans (eq _).symm)
theorem equalityFib (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (massA : sigma (List.finRange r) A=2*n+s) (anchor : Fin r)
    (xs : List (Fin r → Fin n)) (ms : List (matchingSpl r n))
    (cs : matchingSpl r n → List (Fin r × Fin r))
    (dx : enumeratesSpl xs (successFib A anchor))
    (dm : enumeratesSpl ms (admissibleSpl A s anchor))
    (dc : ∀ m∈ms, enumeratesSpl (cs m) (contactSpl m)) :
    ((¬∃ P, feasibleSpl n A s P) → xs.length=ms.length) ∧
    (atMostOneSpl n A s → ms.length=xs.length+externalCountFib ms cs) := by
  obtain ⟨_,_,a,b⟩ := boundsFib A s hs massA anchor xs ms cs dx dm dc
  constructor
  · intro no
    apply a.mpr
    intro m h
    apply List.length_eq_zero_iff.mpr
    apply Classical.byContradiction
    intro v
    obtain ⟨t,p⟩ := List.exists_mem_of_ne_nil (cs m) v
    exact no (no_split_contactSpl A s hs anchor m ((dm.2 m).mp h) t (((dc m h).2 t).mp p))
  · intro one
    exact b.mpr (fun m h => few_marksSpl A s hs anchor m ((dm.2 m).mp h) one _ (dc m h))
end Circle
namespace Circle
variable {r n s : Nat}
def splitCountSh (n s : Nat) (A : Fin r → Nat) :=
  ((partitions r ((List.finRange r).map A)).filter
    (fun bs => bs.length == 2 && sigma bs (res n) == s)).length
def extendSh (A : Fin r → Nat) (i : Nat) := if h : i<r then A ⟨i,h⟩ else 0
theorem rangeSh (hr : 0<r) : ∃ l, List.range r=0::l := by
  cases r with
  | zero => contradiction
  | succ r => exact ⟨_,List.range_succ_eq_map⟩
theorem countSh (A : Fin r → Nat) (l : Block) (e : List.range r=0::l) :
    splitCountSh n s A=(crsSplits n s (extendSh A) 0 l).length := by
  have eq : (0::l).map (extendSh A)=(List.finRange r).map A := by
    rw [← e,← ordFinRange,List.map_map]
    simp [Function.comp_def,extendSh]
  have sz : (0::l).length=r := by rw [← e,List.length_range]
  rw [← crs_split_count,eq,sz]
  rfl
theorem orientSh (A : Fin r → Nat) (P : Fin r → Prop) (h : feasibleSpl n A s P)
    (j : Fin r) : feasibleSpl n A s (fun x => (P x ↔ P j)) := by
  by_cases a : P j
  · simpa only [a,iff_true] using h
  obtain ⟨⟨u,t⟩,⟨v,k⟩,e⟩ := h
  simp only [a,iff_false]
  refine ⟨⟨v,k⟩,⟨u,fun m => m t⟩,?_⟩
  rw [Nat.add_comm]
  refine Eq.trans ?_ e
  congr 5 <;> funext i <;> by_cases h : P i <;> simp [h]
theorem sideSh (A : Fin r → Nat) (P : Fin r → Prop) (h : feasibleSpl n A s P)
    (hr : 0<r) (l : Block) (e : List.range r=0::l) :
    ∃ p ∈ crsSplits n s (extendSh A) 0 l,
      ∀ x : Fin r, x.val ∈ 0::p.1 ↔ (P x ↔ P ⟨0,hr⟩) := by
  classical
  let S := fun x => (P x ↔ P ⟨0,hr⟩)
  let f := fun i => if t : i<r then decide (S ⟨i,t⟩) else false
  let g := fun i => !(f i)
  have b (x : Fin r) : f x.val=decide (S x) := by simp [f]
  have z : f 0=true := by simp [f,S,hr]
  have m (x : Fin r) : x.val∈0::l := by rw [← e]; exact List.mem_range.mpr x.isLt
  have left : (0::l).filter f=0::l.filter f := by simp [z]
  have right : (0::l).filter g=l.filter g := by simp [g,z]
  refine ⟨(l.filter f,l.filter g),?_,?_⟩
  · have nd : (0::l).Nodup := e ▸ List.nodup_range
    rw [crs_split_spec _ _ _ _ _ (List.nodup_cons.mp nd).2]
    obtain ⟨_,⟨j,hj⟩,t⟩ := orientSh A P h ⟨0,hr⟩
    refine ⟨⟨f,rfl⟩,?_,?_⟩
    · have u : j.val∈l.filter g := by
        rw [← right,List.mem_filter]
        exact ⟨m _,by simp [g,b,S,hj]⟩
      exact List.ne_nil_of_mem u
    · change sigma (0::l.filter f) _ %n + sigma (l.filter g) _ %n=_
      rw [← left,← right,← e,← ordFinRange,List.filter_map,List.filter_map]
      simpa [sigma,Function.comp_def,extendSh,b,g,S] using t
  · intro x
    change x.val∈0::l.filter f ↔ S x
    rw [← left,List.mem_filter,b,decide_eq_true_eq]
    exact and_iff_right (m x)
theorem smallSh (A : Fin r → Nat) (hr : 0<r) :
    (splitCountSh n s A=0 → ¬∃ P, feasibleSpl n A s P) ∧
    (splitCountSh n s A≤1 → atMostOneSpl n A s) := by
  obtain ⟨l,e⟩ := rangeSh hr
  rw [countSh A l e]
  constructor
  · rintro z ⟨P,h⟩
    obtain ⟨_,m,_⟩ := sideSh A P h hr l e
    have := List.length_pos_of_mem m
    omega
  · intro z P Q a b i j
    obtain ⟨p,m,g⟩ := sideSh A P a hr l e
    obtain ⟨q,u,v⟩ := sideSh A Q b hr l e
    have eq : p=q := by
      generalize crsSplits n s (extendSh A) 0 l=t at z m u
      match t with
      | [] => contradiction
      | [_] => simp only [List.mem_singleton] at m u; exact m.trans u.symm
      | _::_::_ => simp at z
    subst q
    have hi := (g i).symm.trans (v i)
    have hj := (g j).symm.trans (v j)
    grind
variable [NeZero n]
theorem cycleSh (a : Times) (i : Nat) (l : Block) (roots : List (Fin n)) (z : 0∈roots) :
    ∃ c, c∈ordCycles a roots (i::l) ∧
      ∀ w : Nat → Fin n × Nat, c.2=c.1.map w → (w i).1=0 := by
  let t := res n ((i::l).map a)
  let gs := t::List.replicate l.length 0
  have g : gs∈ordAlloc l.length t := by
    rw [ordAlloc_mem]
    exact ⟨by simp [gs],by rw [show gs=t::List.replicate l.length 0 by rfl,List.sum_cons,
      ((ordAlloc_zero _ _).mp rfl).2,Nat.add_zero]⟩
  refine ⟨ordBuild a i l (0,gs),?_,?_⟩
  · rw [ordCycles,ordProduct_mem]
    exact ⟨l,(ordPerm_mem _ _).mpr (.refl _),_,(ordProduct_mem _ _ _ _).mpr
      ⟨0,z,gs,g,rfl⟩,rfl⟩
  · intro w h
    exact congrArg Prod.fst (List.cons.inj h).1.symm
theorem firstSh (a : Times) (l : Block) (e : List.range r=0::l)
    (hr : 0<r) (hs : s<n) (q : 0<(crsSplits n s a 0 l).length) :
    ∃ m : matchingSpl r n, admissibleSpl (a ∘ Fin.val) s ⟨0,hr⟩ m ∧ ∃ t, contactSpl m t := by
  obtain ⟨⟨u,v⟩,h⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp q)
  have h1 := (List.mem_filter.mp h).2
  cases v with
  | nil => simp at h1
  | cons j v =>
    have hp : [0::u,j::v] ∈ partitions (List.range r).length (List.range r) := by
      rw [e]
      have len : (0::l).length≤l.length+2 := by simp
      have fe : [0::u,j::v]∈(partitions (l.length+2) (0::l)).filter
          (fun b => b.length==2) := by
        rw [crs_part_two]
        exact List.mem_map.mpr ⟨(u,j::v),List.mem_filter.mpr ⟨(List.mem_filter.mp h).1,rfl⟩,rfl⟩
      have b := (List.mem_filter.mp fe).1
      rwa [partitions_stable _ _ len] at b
    have mass : sigma [(0::u).map a,(j::v).map a] (res n)=s := by
      simpa [sigma,res] using h1
    obtain ⟨c,k,c0⟩ := cycleSh a 0 u [(0 : Fin n)] List.mem_cons_self
    obtain ⟨d,m,d0⟩ := cycleSh a j v (List.finRange n) (List.mem_finRange _)
    have set : [c,d]∈ordSets a [0] [0::u,j::v] := by
      simp only [ordSets,ordProduct_mem,List.mem_singleton]
      exact ⟨c,k,[d],⟨d,m,[],rfl,rfl⟩,rfl⟩
    obtain ⟨b,t⟩ := ordSets_sound _ _ _ _ set
    have valid := (ordMatches_iff a (List.range r) s hs [c,d]).mpr
      ⟨_,hp,b,t.trans mass⟩
    obtain ⟨f,w,y,z⟩ := ordReads_exists _ _ _ hs List.nodup_range _ valid
    obtain ⟨p,_,ok⟩ := ordLift a (fun i => (w i).1) hr f (fun i => (w i).2) y
    have perm := (ordParts_shape _ _ _ hp).1
    have mj : j∈List.range r := perm.mem_iff.mp (by simp)
    have j0 : 0≠j := by
      have nd := List.nodup_range.perm perm.symm
      intro r
      subst j
      exact (List.nodup_cons.mp nd).1 (by simp)
    let i : Fin r := ⟨0,hr⟩
    let k : Fin r := ⟨j,List.mem_range.mp mj⟩
    refine ⟨_,ok,(i,k),show i<k by change 0<j; omega,0,0,Nat.zero_le _,Nat.zero_le _,?_⟩
    change (w 0).1+Fin.ofNat n 0=(w j).1+Fin.ofNat n 0
    rw [c0 w (z c (by simp)).2,d0 w (z d (by simp)).2]
theorem oneSh (A : Fin r → Nat) (anchor : Fin r) (hs : s<n)
    (q : 0<splitCountSh n s A) :
    ∃ m : matchingSpl r n, admissibleSpl A s anchor m ∧ ∃ t, contactSpl m t := by
  have hr : 0<r := Nat.lt_of_le_of_lt (Nat.zero_le _) anchor.isLt
  obtain ⟨l,e⟩ := rangeSh hr
  rw [countSh _ _ e] at q
  obtain ⟨m,h,t,k⟩ := firstSh _ _ e hr hs q
  have eq : extendSh A ∘ Fin.val=A := by funext i; simp [extendSh]
  rw [eq] at h
  exact ⟨_,ordReanchor_match A _ anchor m h,t,(ordReanchor_contact _ _ _).mpr k⟩
theorem twoSh (A : Fin r → Nat) (anchor : Fin r) (hs : s<n)
    (mass : sigma (List.finRange r) A=2*n+s) (q : 2≤splitCountSh n s A) :
    ∃ m : matchingSpl r n, admissibleSpl A s anchor m ∧
      ∃ t u, t≠u ∧ contactSpl m t ∧ contactSpl m u := by
  obtain ⟨x,p,g,a,b,c,d,t,u,m,h,k⟩ := crs_finite_witness A anchor s hs mass q
  exact ⟨(x,p,g),⟨a,b,c,d⟩,t,u,m,h,k⟩
theorem sharpSh (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (massA : sigma (List.finRange r) A=2*n+s) (anchor : Fin r)
    (xs : List (Fin r → Fin n)) (ms : List (matchingSpl r n))
    (cs : matchingSpl r n → List (Fin r × Fin r))
    (dx : enumeratesSpl xs (successFib A anchor))
    (dm : enumeratesSpl ms (admissibleSpl A s anchor))
    (dc : ∀ m∈ms, enumeratesSpl (cs m) (contactSpl m)) :
    let N := xs.length
    let M := ms.length
    let D := externalCountFib ms cs
    let q := splitCountSh n s A
    M≤N+D ∧ N≤M ∧ (N=M ↔ q=0) ∧ (M=N+D ↔ q≤1) := by
  intro N M D q
  have hr : 0<r := Nat.lt_of_le_of_lt (Nat.zero_le _) anchor.isLt
  obtain ⟨a,b,h,k⟩ := boundsFib A s hs massA anchor xs ms cs dx dm dc
  obtain ⟨h',k'⟩ := equalityFib A s hs massA anchor xs ms cs dx dm dc
  obtain ⟨u,v⟩ := smallSh (n:=n) (s:=s) A hr
  refine ⟨a,b,⟨?_,fun e => h' (u e)⟩,⟨?_,fun e => k' (v e)⟩⟩
  · intro e
    apply Classical.byContradiction
    intro t
    obtain ⟨m,g,z,c⟩ := oneSh A anchor hs (show 0<q by omega)
    have j := (dm.2 m).mpr g
    have w := List.length_pos_of_mem (((dc m j).2 z).mpr c)
    exact Nat.ne_of_gt w (h.mp e m j)
  · intro e
    apply Classical.byContradiction
    intro t
    obtain ⟨m,g,z,y,d,c,f⟩ := twoSh A anchor hs massA (show 2≤q by omega)
    have j := (dm.2 m).mpr g
    have left := ((dc m j).2 z).mpr c
    have right := ((dc m j).2 y).mpr f
    have l := k.mp e m j
    generalize cs m=w at left right l
    match w with
    | [] => contradiction
    | [_] => simp only [List.mem_singleton] at left right; exact d (left.trans right.symm)
    | _::_::_ => simp at l
def sumsSh (n s : Nat) (A : Fin r → Nat) :=
  sumPairs (partitions r ((List.finRange r).map A)) (unscaled n (ordWeight n) s)
theorem boundsSh (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (massA : sigma (List.finRange r) A=2*n+s) (anchor : Fin r)
    (xs : List (Fin r → Fin n)) (dx : enumeratesSpl xs (successFib A anchor)) :
    let N := xs.length
    let M := (sumsSh n s A).1
    let D := (sumsSh n s A).2
    let q := splitCountSh n s A
    M≤N+D ∧ N≤M ∧ (N=M ↔ q=0) ∧ (M=N+D ↔ q≤1) := by
  obtain ⟨ms,cs,dm,dc,_⟩ := anchored_halfSpl A s hs anchor
  have d : externalCountFib ms cs=(sumsSh n s A).2 :=
    intD_exact A s hs anchor ms cs dm (fun m _ => dc m)
  have m : ms.length=(sumsSh n s A).1 := ordM_exact A anchor hs ms dm
  have h := sharpSh A s hs massA anchor xs ms cs dx dm (fun m _ => dc m)
  dsimp only at h
  rw [d,m] at h
  exact h
omit [NeZero n] in
theorem singleSh (A : Fin r → Nat) (hr : 0<r) (hs : s<n)
    (massA : sigma (List.finRange r) A=2*n+s) :
    let B := (List.finRange r).map A
    (partitions r B).filter (fun b => b.length == 1)=[[B]] ∧ res n B=s := by
  intro B
  have len : B.length=r := by simp [B]
  have ne : B≠[] := fun e => by simp [e] at len; omega
  constructor
  · cases r with
    | zero => contradiction
    | succ r => rw [crs_part_one]; simp [ne]
  · change sigma (List.finRange r) A%n=s
    rw [massA,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hs]
omit [NeZero n] in
theorem positiveSh (A : Fin r → Nat) (hr : 0<r) (hs : s<n)
    (massA : sigma (List.finRange r) A=2*n+s) :
    0<(sumsSh n s A).1 := by
  let B := (List.finRange r).map A
  obtain ⟨p,q⟩ := singleSh A hr hs massA
  have h : [B]∈partitions r B :=
    (List.mem_filter.mp (show [B]∈(partitions r B).filter (fun b => b.length == 1) by
      rw [p]; exact List.mem_cons_self)).1
  have f (t : Nat) : 0<factorial t := by
    induction t with
    | zero => exact Nat.zero_lt_one
    | succ t ih => rw [factorial]; exact Nat.mul_pos (Nat.succ_pos _) ih
  have g (t : Nat) : 0<ordChoose (s+t) t := by
    induction t with
    | zero => simp [ordChoose]
    | succ t ih =>
      rw [Nat.add_succ,ordChoose]
      omega
  have u : 0<(unscaled n (ordWeight n) s [B]).1 := by
    change res n B=s at q
    simp [unscaled,sigma,ordWeight,q]
    exact Nat.mul_pos (f _) (g _)
  exact Nat.lt_of_lt_of_le u (unit_le_mass _ _ (List.mem_map.mpr ⟨_,h,rfl⟩))
theorem relativeSh (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (massA : sigma (List.finRange r) A=2*n+s) (anchor : Fin r)
    (xs : List (Fin r → Fin n)) (dx : enumeratesSpl xs (successFib A anchor)) :
    let M := (sumsSh n s A).1
    0<M ∧ xs.length≤M ∧ 2*n*(M-xs.length) ≤ (r*(r-1)+2*(r-1)*s)*M := by
  intro M
  have hr : 0<r := Nat.lt_of_le_of_lt (Nat.zero_le _) anchor.isLt
  obtain ⟨a,b,_,_⟩ := boundsSh A s hs massA anchor xs dx
  refine ⟨positiveSh A hr hs massA,b,?_⟩
  have non : (List.finRange r).map A≠[] := by
    intro e
    have t := congrArg List.length e
    simp at t
    omega
  have t := partition_upperD n (Nat.pos_of_ne_zero (NeZero.ne n)) (ordWeight n)
    ((List.finRange r).map A) non s r (by simp)
  rw [List.length_map,List.length_finRange] at t
  change 2*n*(sumsSh n s A).2+(r+2*s)*M≤(r*r+2*r*s)*M at t
  have v : r*r+2*r*s=(r*(r-1)+2*(r-1)*s)+(r+2*s) := by
    have h : r-1+1=r := by omega
    conv => lhs; lhs; rhs; rw [← h]
    conv => lhs; rhs; lhs; rhs; rw [← h]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one]
    omega
  rw [v,Nat.add_mul _ (r+2*s) M] at t
  exact Nat.le_trans (Nat.mul_le_mul_left (2*n) (show M-xs.length≤(sumsSh n s A).2 by
    unfold M; omega)) (Nat.le_of_add_le_add_right t)
theorem precisionSh (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (massA : sigma (List.finRange r) A=2*n+s) (anchor : Fin r)
    (xs : List (Fin r → Fin n)) (dx : enumeratesSpl xs (successFib A anchor))
    (k : Nat) (small : k*(r*(r+s))<n) :
    let M := (sumsSh n s A).1
    0<M ∧ xs.length≤M ∧ k*(M-xs.length)<M := by
  intro M
  obtain ⟨p,b,t⟩ := relativeSh A s hs massA anchor xs dx
  refine ⟨p,b,?_⟩
  have aux : r*(r-1)+2*(r-1)*s ≤ 2*(r*(r+s)) := by
    have h := Nat.mul_le_mul_left r (Nat.sub_le r 1)
    have z := Nat.mul_le_mul_right s (Nat.mul_le_mul_left 2 (Nat.sub_le r 1))
    rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc 2 r s]
    omega
  have q := Nat.mul_le_mul_left k (Nat.le_trans t (Nat.mul_le_mul_right M aux))
  have d := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left small
    (show 0<2 by omega)) p
  have l : (2*n)*(k*(M-xs.length))=k*(2*n*(M-xs.length)) := by
    rw [← Nat.mul_assoc,Nat.mul_comm (2*n),Nat.mul_assoc]
  have u : k*(2*(r*(r+s))*M)=2*(k*(r*(r+s)))*M := by
    rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm k 2,Nat.mul_assoc 2 k]
  apply Nat.lt_of_mul_lt_mul_left (a:=2*n)
  rw [l]
  exact Nat.lt_of_le_of_lt q (u.symm ▸ d)
theorem uniformSh (R S : Nat → Nat)
    (small : ∀ k, ∃ n₀, ∀ n≥n₀, k*(R n*(R n+S n))<n) :
    ∀ k, ∃ n₀, ∀ n≥n₀, ∀ [NeZero n], ∀ (A : Fin (R n) → Nat) (anchor : Fin (R n)),
      S n<n → sigma (List.finRange (R n)) A=2*n+S n →
      ∀ xs : List (Fin (R n) → Fin n), enumeratesSpl xs (successFib A anchor) →
        let M := (sumsSh n (S n) A).1
        0<M ∧ xs.length≤M ∧ k*(M-xs.length)<M := by
  intro k
  obtain ⟨n₀,h⟩ := small k
  exact ⟨n₀,fun n hn _ A anchor hs m xs e => precisionSh A _ hs m anchor xs e k (h n hn)⟩
omit [NeZero n] in
theorem first_onlySh (l : Block) (ne : l ≠ []) (hs : s<n)
    (no : ((partitions l.length l).filter
      (fun bs => bs.length == 2 && sigma bs (res n) == s)).length=0)
    (bs : Blocks) (mem : bs∈partitions l.length l) (ok : sigma bs (res n)=s) :
    bs.length=1 := by
  cases l with
  | nil => contradiction
  | cons i l =>
    rw [List.length_cons,partitions,List.mem_flatMap] at mem
    obtain ⟨⟨u,v⟩,c,h⟩ := mem
    obtain ⟨ts,m,rfl⟩ := List.mem_map.mp h
    have e : res n (i::u)+sigma ts (res n)=s := ok
    have b : sigma ts (res n)%n=res n v := (parts_data n _ v ts m).2
    rw [Nat.mod_eq_of_lt (by omega)] at b
    by_cases z : v=[]
    · have t := (ordParts_shape _ v ts m).2
      have d := (ordParts_shape _ v ts m).1
      cases ts with
      | nil => rfl
      | cons x xs =>
        have p := d.length_eq
        simp [z] at p
        exact False.elim (t x List.mem_cons_self p.1)
    have f : (u,v)∈crsSplits n s id i l := by
      apply List.mem_filter.mpr
      refine ⟨c,?_⟩
      have a : res n (i::u)+res n v=s := by omega
      simpa [z,sigma,res] using a
    have w := (crs_split_count n s id i l)
    simp only [List.map_id] at w
    have k := List.length_pos_of_mem f
    omega
omit [NeZero n] in
theorem filter_zeroSh {α : Type} (l : List α) (b : α → Bool) (f : α → Nat)
    (h : ∀ x∈l, b x=false → f x=0) :
    sigma l f=sigma (l.filter b) f := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have e := ih (fun y z => h _ (List.mem_cons_of_mem _ z))
    cases t : b x
    · have u := h _ List.mem_cons_self t
      simp [sigma,t,u] at e ⊢
      exact e
    · simp [sigma,t] at e ⊢
      exact e
theorem baselineSh (A : Fin r → Nat) (s : Nat) (hs : s<n)
    (massA : sigma (List.finRange r) A=2*n+s) (anchor : Fin r)
    (xs : List (Fin r → Fin n)) (dx : enumeratesSpl xs (successFib A anchor))
    (no : splitCountSh n s A=0) :
    xs.length=factorial (r-1)*ordChoose (s+r-1) (r-1) := by
  have hr : 0<r := Nat.lt_of_le_of_lt (Nat.zero_le _) anchor.isLt
  let B := (List.finRange r).map A
  have len : B.length=r := by simp [B]
  have ne : B≠[] := fun e => by simp [e] at len; omega
  obtain ⟨one,w⟩ := singleSh A hr hs massA
  have a := (boundsSh A s hs massA anchor xs dx).2.2.1.mpr no
  rw [a]
  change sigma (partitions r B) (fun bs => (unscaled n (ordWeight n) s bs).1)=_
  rw [filter_zeroSh _ (fun bs => bs.length == 1),one]
  · simp [unscaled,sigma,ordWeight,w,show s+(r-1)=s+r-1 by omega]
  · intro bs mem f
    unfold unscaled
    split
    · rename_i ok
      have t := first_onlySh B ne hs (by rw [len]; exact no) bs (by rw [len]; exact mem) ok
      simp [t] at f
    · rfl
end Circle
namespace Circle
theorem bounds_placements (n r s : Nat) [NeZero n] (hr : 0<r) (A : Fin r → Nat)
    (hs : s<n) (massA : sigma (List.finRange r) A=2*n+s) :
    let N := placements (((List.finRange r).map A).drop 1) (arc (0 : Fin n) (A ⟨0,hr⟩))
    let M := (sumsSh n s A).1
    let D := (sumsSh n s A).2
    let q := splitCountSh n s A
    0<M ∧ (M:Int)-D ≤ N ∧ N ≤ M ∧ (N=M ↔ q=0) ∧ (N=(M:Int)-D ↔ q≤1) ∧
      (q=0 → N=(↑(factorial (r-1)*ordChoose (s+r-1) (r-1)) : Int)) ∧
      2*n*((M:Int)-N) ≤ ↑((r*(r-1)+2*(r-1)*s)*M) := by
  intro N M D q
  obtain ⟨xs,e⟩ := place_listFib A s hs massA ⟨0,hr⟩
  have z : N = xs.length := placementsUspl r hr A xs e
  obtain ⟨m,x,h,j⟩ := boundsSh A s hs massA _ xs e
  obtain ⟨pos,_,rel⟩ := relativeSh A s hs massA _ xs e
  refine ⟨pos,by omega,by omega,by omega,by omega,fun no => ?_,?_⟩
  · rw [z,baselineSh A s hs massA _ xs e no]
  · rw [z,← Int.ofNat_sub x]
    simpa only [Int.natCast_mul,show ((2:Nat):Int)=2 by decide] using (Int.ofNat_le.mpr rel)
end Circle
