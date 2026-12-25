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
theorem plus_one (k : Nat) : Fin.ofNat n (k+1) = Fin.ofNat n k + 1 := by
  apply Fin.ext
  change (k+1)%n = (k%n + 1%n)%n
  rw [← Nat.add_mod]
def tot {α : Type} (xs : List α) (f : α → Int) := (xs.map f).sum
@[simp] theorem tn {α : Type} (f : α → Int) : tot [] f = 0 := rfl
@[simp] theorem tc {α : Type} (x : α) (xs : List α) (f : α → Int) : tot (x::xs) f = f x + tot xs f := by simp [tot]
def S (f : Fin n → Int) := tot (List.finRange n) f
omit [NeZero n] in
theorem sadd (f g : Profile n) : S (fun x => f x + g x) = S f + S g := by
  unfold S
  induction List.finRange n <;> simp_all <;> omega
omit [NeZero n] in
theorem smul (a : Int) (f : Profile n) : S (fun x => a * f x) = a * S f := by
  unfold S
  induction List.finRange n <;> simp_all [Int.mul_add]
omit [NeZero n] in
theorem ssub (f g : Profile n) : S (fun x => f x - g x) = S f - S g := by
  unfold S
  induction List.finRange n <;> simp_all <;> omega
omit [NeZero n] in
theorem scon (a : Int) : S (n:=n) (fun _ => a) = n * a := by
  have aux (l : List (Fin n)) : tot l (fun _ => a) = (l.length : Int) * a := by
    induction l <;> simp_all [Int.add_mul, Int.add_comm]
  simp [S, aux]
omit [NeZero n] in
theorem sum_swap (f : Fin n → Fin n → Int) : S (fun x => S (f x)) = S (fun y => S (fun x => f x y)) := by
  have aux (l : List (Fin n)) :
      tot l (fun x => S (f x)) = S (fun y => tot l (fun x => f x y)) := by
    induction l with
    | nil => simp [scon]
    | cons x xs ih => simp only [tc, sadd, ih]
  exact aux _
omit [NeZero n] in
theorem pick (v : Fin n) (f : Profile n) : S (fun x => hit x v * f x) = f v := by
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
theorem shift (t : Fin n) (f : Profile n) : S (fun x => f (x+t)) = S f := by
  let h (x y : Fin n) := hit y (x+t) * f y
  have a (y : Fin n) : S (fun x => h x y) = f y := by
    have e (x : Fin n) : hit y (x+t) = hit x (y+inv t) := by
      simp only [hit, eq_comm (a:=y) (b:=x+t), move x t y]
    simp only [h, e]
    exact pick _ (fun _ => f y)
  have b (x : Fin n) : S (h x) = f (x+t) := pick _ _
  simpa only [a,b] using sum_swap h
def D (f : Profile n) (x : Fin n) := f x - f (x + inv 1)
theorem darc (s : Fin n) (k : Nat) (x : Fin n) : D (arc s k) x = hit s x - hit (s + Fin.ofNat n k) x := by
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
theorem put_comm (f : Profile n) (a b : Tile) (s t : Fin n) : put (put f a s) b t = put (put f b t) a s := by
  funext x
  unfold put
  omega
theorem dput (f : Profile n) (a : Tile) (s v : Fin n) : D (put f a s) v = D f v + sign a * (hit s v - hit s (v + inv (Fin.ofNat n (len a)))) := by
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
theorem rot_put (t : Fin n) (f : Profile n) (a : Tile) (s : Fin n) : rot t (put f a (s+t)) = put (rot t f) a s := by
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
theorem C_rot (as : List Tile) (f : Profile n) (t : Fin n) : C as (rot t f) = C as f := by
  induction as generalizing f with
  | nil => exact two_rot f t
  | cons a as ih =>
    rw [C,C, ← shift t (fun s => C as (put f a s))]
    simp only [← rot_put, ih]
theorem C_flat (a : Tile) (as : List Tile) (f : Profile n) (h : ∀ v, D f v = 0) : C (a::as) f = n * C as (put f a 0) := by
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
theorem omit_exchange (as : List Tile) (F : Fin n → Tile → List Tile → Int) : S (fun s => omitSum as (F s)) = omitSum as (fun a bs => S (fun s => F s a bs)) := by
  induction as generalizing F with
  | nil => simp [omitSum,scon]
  | cons a as ih =>
    simp only [omitSum, sadd]
    rw [ih (fun s b bs => F s b (a::bs))]
abbrev Counter (n : Nat) := List Tile → Profile n → Int
def term (K : Counter n) (v : Fin n) (f : Profile n) (a : Tile) (bs : List Tile) :=
  sign a * (K bs (put f a (v + inv (Fin.ofNat n (len a)))) - K bs (put f a v))
theorem sum_term (v : Fin n) (f : Profile n) (a b : Tile) (bs : List Tile) : S (fun s => term C v (put f a s) b bs) = term C v f b (a::bs) := by
  simp only [term, put_comm f a, smul, ssub, C]
theorem strip (v : Fin n) (f : Profile n) (a : Tile) (as : List Tile) : S (fun s => D (put f a s) v * C as (put f a s)) = D f v * C (a::as) f - term C v f a as := by
  simp only [dput, Int.add_mul, Int.mul_assoc, Int.sub_mul, sadd, smul, ssub, pick, C, term]
  rw [Int.mul_sub,Int.mul_sub]
  omega
theorem conservation (as : List Tile) (f : Profile n) (v : Fin n) : D f v * C as f = omitSum as (term C v f) := by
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
theorem omit_congr (as : List Tile) (F G : Tile → List Tile → Int) (h : ∀ a bs, bs.length + 1 = as.length → F a bs = G a bs) : omitSum as F = omitSum as G := by
  induction as generalizing F G with
  | nil => rfl
  | cons a as ih =>
    rw [omitSum,omitSum,h a as rfl]
    congr 1
    apply ih
    intro b bs hbs
    apply h
    simp [hbs]
theorem solve_correct (k : Nat) (as : List Tile) (f : Profile n) (h : as.length ≤ k) : solve k as f = C as f := by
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
theorem excess (f : Profile n) (m : S f = 2 * (n : Int) + 1) (h : ∀ x, 2 ≤ f x) (s : Fin n) : exactTwo (put f none s) = f s - 2 := by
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
theorem completion (f : Profile n) (m : S f = 2 * (n : Int) + 1) : C [none] f = covered f := by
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
theorem reduce_cover (ls : List Nat) (f : Profile n) (m : S f + (ls.sum : Int) = 2 * (n : Int) + 1) : C (augment ls) f = placements ls f := by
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
theorem exact_count (n : Nat) [NeZero n] (a : Nat) (ls : List Nat) (h : a + ls.sum = 2*n + 1) : count n a ls = placements ls (arc (0 : Fin n) a) := by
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
theorem all_starts (n : Nat) [NeZero n] (a : Nat) (ls : List Nat) (h : a + ls.sum = 2*n + 1) : placements (a::ls) (fun _ : Fin n => 0) = (n : Int) * count n a ls := by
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
theorem Jumps.extend {j : Jumps n} {f : Profile n} (h : j.valid f) (a : Tile) (s : Fin n) : (j.add a s).valid (put f a s) := by
  constructor
  · intro x
    simp only [add, dput, h.1, hit, move s (Fin.ofNat n (len a)) x]
  · intro x hx
    simp only [add, List.mem_cons, not_or] at hx
    simp [add, h.2 x hx.2.2, hit, Ne.symm hx.1, Ne.symm hx.2.1]
theorem Jumps.no_jump {j : Jumps n} {f : Profile n} (h : j.valid f) (p : j.find = none) (v : Fin n) : D f v = 0 := by
  rw [← h.1]
  by_cases hv : v ∈ j.sites
  · simpa using List.find?_eq_none.mp p v hv
  · exact h.2 _ hv
theorem Jumps.nonzero {j : Jumps n} {f : Profile n} (h : j.valid f) (v : Fin n) (p : j.find = some v) : D f v ≠ 0 := by
  rw [← h.1]
  simpa using List.find?_some (show j.sites.find? (fun y => j.value y != 0) = some v from p)
def remaining (ls : List Tile) :=
  tot ls (fun a => sign a * (len a : Int))
theorem mass_put (f : Profile n) (a : Tile) (s : Fin n) : S (put f a s) = S f + sign a * (len a : Int) := by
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
theorem omit_mass (ls : List Tile) (F G : Tile → List Tile → Int) (h : ∀ a bs, bs.length + 1 = ls.length → remaining bs + sign a * (len a : Int) = remaining ls → F a bs = G a bs) : omitSum ls F = omitSum ls G := by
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
theorem collect_sum (ls : List Tile) (F : Tile → List Tile → Stats) : (collect ls F).answer = omitSum ls (fun a bs => (F a bs).answer) := by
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
theorem leaf_correct (j : Jumps n) (f : Profile n) (h : j.valid f) (m : S f + remaining [] = 2 * (n : Int)) : (leaf j).answer = C [] f := by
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
theorem run_correct (k : Nat) (ls : List Tile) (j : Jumps n) (f : Profile n) (hj : j.valid f) (m : S f + remaining ls = 2 * (n : Int)) (hk : ls.length ≤ k) : (run k ls j).answer = C ls f := by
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
theorem fast_correct (n : Nat) [NeZero n] (a : Nat) (ls : List Nat) (h : a + ls.sum = 2*n+1) : (fast n a ls).answer = placements ls (arc (0 : Fin n) a) := by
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
theorem collect_bound (ls : List Tile) (F : Tile → List Tile → Stats) (l m : Nat) (h : ∀ a bs, bs.length+1 = ls.length → (F a bs).leaves ≤ l ∧ (F a bs).nodes ≤ m) : (collect ls F).leaves ≤ ls.length*l ∧ (collect ls F).nodes ≤ ls.length*m := by
  induction ls generalizing F with
  | nil => simp [collect]
  | cons a as ih =>
    have ht := ih (fun b bs => F b (a::bs)) (fun b bs e => h b _ (by simp [e]))
    have hh := h a as rfl
    simp only [collect,List.length_cons,Nat.succ_mul]
    omega
theorem run_size (k : Nat) (ls : List Tile) (j : Jumps n) (he : ls.length = k) : (run k ls j).leaves ≤ leavesMax k ∧ (run k ls j).nodes ≤ nodesMax k := by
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
theorem fast_size (n : Nat) [NeZero n] (a : Nat) (ls : List Nat) : (fast n a ls).leaves ≤ 2^(ls.length+1) * factorial (ls.length+1) ∧ (fast n a ls).nodes ≤ nodesMax (ls.length+1) := by
  rw [← full_leaves]
  exact run_size _ (augment ls) _ (by simp [augment])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem trillion : placements [500000000000,500000000000,500000000001] (arc (0 : Fin 1000000000000) 500000000000) = 5999999999994 := by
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
theorem reversal : placements [2,4,5] (arc (0 : Fin 6) 2) = 26 ∧ placements [3,3,5] (arc (0 : Fin 6) 2) = 24 ∧ placements [3,4,4] (arc (0 : Fin 6) 2) = 26 ∧ placements [3,3,4] (arc (0 : Fin 6) 3) = 30 := by
  refine ⟨?_,?_,?_,?_⟩ <;> rw [← fast_correct _ _ _ (by decide)] <;> decide +kernel
def pairs (n a b c d : Nat) :=
  (if a+b=n then 1 else 0)+(if a+c=n then 1 else 0)+
  (if a+d=n then 1 else 0)+(if b+c=n then 1 else 0)+
  (if b+d=n then 1 else 0)+(if c+d=n then 1 else 0)+
  (if a=1 then 1 else 0)+(if b=1 then 1 else 0)+
  (if c=1 then 1 else 0)+(if d=1 then 1 else 0)
theorem pair_moves (t : Nat) (h : 3 ≤ t) : pairs (2*t) (t-1) (t-1) (t+1) (t+2) = 2 ∧ pairs (2*t) (t-1) t t (t+2) = 1 ∧ pairs (2*t) (t-1) t (t+1) (t+1) = 2 ∧ pairs (2*t) t t t (t+1) = 3 := by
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
theorem score_witness (n : Nat) : (4 ≤ n → pairs n 1 2 (n-1) (n-1) = 3) ∧ (7 ≤ n → pairs n 3 3 (n-4) (n-1) = 0) ∧ pairs 5 2 2 3 4 = 2 ∧ pairs 6 2 3 3 5 = 1 := by
  unfold pairs
  grind
theorem score_moves (t : Nat) (h : 3 ≤ t) : score (2*t) (pairs (2*t) (t-1) t t (t+2)) < score (2*t) (pairs (2*t) (t-1) (t-1) (t+1) (t+2)) ∧ score (2*t) (pairs (2*t) (t-1) t (t+1) (t+1)) < score (2*t) (pairs (2*t) t t t (t+1)) := by
  obtain ⟨h1,h2,h3,h4⟩ := pair_moves t h
  rw [h1,h2,h3,h4]
  simp [score, Int.sub_mul]
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem unit_transfer : placements [699,400,602] (arc (0 : Fin 1000) 300) = 24 ∧ placements [700,400,601] (arc (0 : Fin 1000) 300) = 2012 ∧ placements [13,8,14] (arc (0 : Fin 20) 6) = 52 ∧ placements [14,8,13] (arc (0 : Fin 20) 6) = 52 := by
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
theorem ticks_perm {a b : List (Fin n)} (h : a.Perm b) (v : Fin n) : ticks a v = ticks b v := by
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
theorem visits_flow (w : Walks n) (v : Fin n) : D (visits w) v = ticks (w.map Prod.fst) v - ticks (ends w) v := by
  induction w with
  | nil => simp [D,visits,ticks,ends]
  | cons p w ih =>
    obtain ⟨x,k⟩ := p
    have e := darc x k v
    simp only [D,visits,ticks,ends,List.map_cons,tc] at *
    omega
theorem same_flow (f g : Profile n) (m : S f = S g) (d : ∀ v, D f v = D g v) : f = g := by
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
theorem reach (f : Profile n) (x : Fin n) (a b : List (Fin n)) (d : ∀ v, D f v = ticks (x::a) v - ticks b v) (k fuel : Nat) (m : S f = (k : Int) + fuel) (ok : ∀ v, arc x k v ≤ f v) : ∃ j : Nat, x + Fin.ofNat n j ∈ b ∧ ∀ v, arc x j v ≤ f v := by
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
theorem decompose (a b : List (Fin n)) (f : Profile n) (d : ∀ v, D f v = ticks a v - ticks b v) (h : ∀ v, 0 ≤ f v) (m : S f < n) (len : a.length = b.length) : ∃ w : Walks n, w.map Prod.fst = a ∧ (ends w).Perm b ∧ visits w = f := by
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
theorem slack_matching (w : Walks n) (s : Nat) (m : span w = 2*n+s) (hs : s < n) : (∀ v, 2 ≤ visits w v) ↔ ∃ g : Walks n, g.map Prod.fst = w.map Prod.fst ∧ (ends g).Perm (ends w) ∧ span g = s := by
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
theorem few_choices (xs : List Nat) (h : xs.sum ≤ 1) : multiplicity xs = xs.sum+1 := by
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
theorem contact_bound (xs : List Nat) : 2*(multiplicity xs-1) ≤ multiplicity xs * xs.sum ∧ (2*(multiplicity xs-1) = multiplicity xs * xs.sum ↔ xs.sum ≤ 1) := by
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
theorem block_budget (n s : Nat) (h : 0 < n) (xs : List Nat) (positive : ∀ x ∈ xs, 0 < x) (mass_eq : xs.sum = 2*n+s) (feasible : (xs.map (fun x => x % n)).sum = s) : (xs.map (fun x => x / n)).sum = 2 ∧ xs.length ≤ 2+s := by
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
theorem residue_intervals (n s w : Nat) (hs : s < n) (hw : w ≤ 2*n+s) : w%n ≤ s ↔ smallResidue n s w := by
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
theorem placements_rot (ls : List Nat) (f : Profile n) (t : Fin n) : placements ls (rot t f) = placements ls f := by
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
theorem any_total (a : Nat) (ls : List Nat) : placements (a::ls) (fun _ : Fin n => 0) = (n:Int)*placements ls (arc 0 a : Profile n) := by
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
theorem split_data (xs : Block) (p : Block × Block) (hp : p ∈ cuts xs) : p.1.sum + p.2.sum = xs.sum ∧ p.1.length + p.2.length = xs.length := by
  induction xs generalizing p with
  | nil => simp [cuts] at hp; subst p; simp
  | cons x xs ih =>
    simp only [cuts,List.mem_append,List.mem_map] at hp
    rcases hp with ⟨q,h,rfl⟩|⟨q,h,rfl⟩ <;>
      have := ih q h <;> simp only [List.sum_cons,List.length_cons] <;> omega
theorem sigma_mul {α : Type} (xs : List α) (f : α → Nat) (c : Nat) : sigma xs (fun x => c*f x) = c*sigma xs f := by
  induction xs <;> simp_all [sigma,Nat.mul_add]
theorem choices_all (xs : Block) : sigma (cuts xs) (fun p => (cuts p.1).length) = 3^xs.length := by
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
theorem parts_data (n k : Nat) (xs : Block) (bs : Blocks) (h : bs ∈ partitions k xs) : sigma bs List.length = xs.length ∧ sigma bs (res n) % n = res n xs := by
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
theorem feasible_step (n : Nat) (_hn : 0<n) (a : Block) (v s t : Nat) (h : v%n = t) (hs : s<n) : res n a + v = s ↔ res n a + t = s ∧ v=t := by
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
theorem cross_sum (n : Nat) (a : Block) (ys : Blocks) : sigma ys (interaction n a) = (a.length+res n a)*sigma ys List.length+a.length*sigma ys (res n) := by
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
theorem direct_step (n : Nat) (hn : 0<n) (w : Block → Nat) (s : Nat) (hs : s<n) (a v : Block) (k : Nat) (bs : Blocks) (hb : bs ∈ partitions k v) : directPair n w s (a::bs) = liftBlock n w s a v (directPair n w (res n v) bs) := by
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
theorem pair_cons {α : Type} (x : α) (l : List α) (f : α → Nat × Nat) : sumPairs (x::l) f = plusPair (f x) (sumPairs l f) := by
  simp [sumPairs,sigma,plusPair]
theorem pair_map {α β : Type} (l : List α) (g : α → β) (f : β → Nat × Nat) : sumPairs (l.map g) f = sumPairs l (fun a => f (g a)) := by
  simp [sumPairs,sigma,Function.comp_def]
theorem pair_flat {α β : Type} (l : List α) (g : α → List β) (f : β → Nat × Nat) : sumPairs (l.flatMap g) f = sumPairs l (fun a => sumPairs (g a) f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,pair_cons,← ih]
    simp [sumPairs,plusPair,sigma]
theorem pair_congr {α : Type} (l : List α) (f g : α → Nat × Nat) (h : ∀ x ∈ l, f x = g x) : sumPairs l f = sumPairs l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [pair_cons,pair_cons,h a (by simp),ih (fun x hx => h x (by simp [hx]))]
theorem lift_sum (n : Nat) (w : Block → Nat) (s : Nat) (a v : Block) (ys : List Blocks) (f : Blocks → Nat × Nat) : sumPairs ys (fun bs => liftBlock n w s a v (f bs)) = liftBlock n w s a v (sumPairs ys f) := by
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
theorem dp_exact (n : Nat) (hn : 0<n) (w : Block → Nat) (k : Nat) (xs : Block) : partDP n w k xs = sumPairs (partitions k xs) (directPair n w (res n xs)) := by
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
theorem flat_eq {α β : Type} (l : List α) (f g : α → List β) (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.flatMap_cons,h a (by simp),ih (fun x hx => h x (by simp [hx]))]
theorem partitions_stable (xs : Block) (k : Nat) (h : xs.length ≤ k) : partitions k xs = partitions xs.length xs := by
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
theorem first_bound (xs : Block) : sigma (cuts xs) (fun p => firstChoices p.1) ≤ 3^xs.length := by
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
theorem pair_kernel (n : Nat) (a b : Block) : interaction n a b = a.length*b.length + b.length*res n a + a.length*res n b := by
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
theorem mask_cuts (xs : Block) : cuts xs = (allMasks xs.length).map (splitMask xs) := by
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
theorem trace_join (t h : E → V) (x y : V) (u v : List E) : traceWalk t h x (u++v) y ↔ ∃ z, traceWalk t h x u z ∧ traceWalk t h z v y := by
  induction u generalizing x with
  | nil => simp [traceWalk]
  | cons a u ih =>
    simp only [List.cons_append,traceWalk,ih]
    constructor
    · rintro ⟨e,z,f,g⟩
      exact ⟨z,⟨e,f⟩,g⟩
    · rintro ⟨z,⟨e,f⟩,g⟩
      exact ⟨e,z,f,g⟩
theorem gain_append (d : E → Fin n) (u v : List E) : gainSum d (u++v) = gainSum d u + gainSum d v := by
  induction u <;> simp_all [gainSum,assoc]
omit [NeZero n] in
theorem split_repeat (t : E → V) (es : List E) (h : ¬(es.map t).Nodup) : ∃ a b c u v, es=a++u::(b++v::c) ∧ t u=t v := by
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
theorem closed_zero (t h : E → V) (d : E → Fin n) (test : simpleTest t h d) (w : List E) (x : V) (hw : traceWalk t h x w x) : gainSum d w = 0 := by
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
theorem propagate (t h : E → V) (d : E → Fin n) (f : V → Fin n) (hf : respects t h d f) (x y : V) (w : List E) (hw : traceWalk t h x w y) : f y = f x + gainSum d w := by
  induction w generalizing x with
  | nil =>
    have e : x=y := hw
    simp [e,gainSum]
  | cons a w ih =>
    rw [traceWalk] at hw
    rw [ih _ hw.2,hf a,hw.1,gainSum,assoc]
theorem consistent_cycles (t h : E → V) (d : E → Fin n) (conn : pathsExist t h) (root : V) : simpleTest t h d ↔ ∀ p : Fin n, ∃ f : V → Fin n, (respects t h d f ∧ f root=p) ∧ ∀ g : V → Fin n, respects t h d g → g root=p → g=f := by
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
theorem flux_perm (t h : E → V) (a b : List E) (p : a.Perm b) (f : V → Int) : flux t h a f = flux t h b f := by
  unfold flux
  induction p <;> simp_all only [tc] <;> omega
theorem flux_append (t h : E → V) (a b : List E) (f : V → Int) : flux t h (a++b) f = flux t h a f + flux t h b f := by
  simp [flux,tot]
theorem flux_trace (t h : E → V) (a : List E) (f : V → Int) (x y : V) (w : traceWalk t h x a y) : flux t h a f = f x - f y := by
  induction a generalizing x with
  | nil => simp [flux,show x=y from w]
  | cons e es ih =>
    rw [traceWalk] at w
    have q := ih _ w.2
    simp only [flux,tc,w.1] at q ⊢
    omega
theorem flux_closed (t h : E → V) (xs : List E) (P : V → Prop) (cl : ∀ e ∈ xs, P (t e) → P (h e)) (b : balanced t h xs) : ∀ e ∈ xs, P (t e) ↔ P (h e) := by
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
theorem strong_connected (t h : E → V) (xs : List E) (b : balanced t h xs) (j : joined t h xs) : pathsExist t h := by
  intro x y
  let P := fun v => ∃ w, traceWalk t h x w v
  have p : P x := ⟨[],rfl⟩
  refine j P (flux_closed t h xs P ?_ b) x y p
  rintro e _ ⟨w,hw⟩
  exact ⟨w++[e],(trace_join t h _ _ _ _).mpr ⟨t e,hw,by simp [traceWalk]⟩⟩
theorem take_trail (t h : E → V) (k : Nat) (xs : List E) (l : xs.length ≤ k) (a b : V) (p : ∀ f, flux t h xs f = f a - f b) : ∃ w ys, xs.Perm (w++ys) ∧ traceWalk t h a w b := by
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
theorem split_seen (t h : E → V) (x z : V) (w : List E) (hw : traceWalk t h x w x) (hz : seenVertex t x w z) : ∃ u v, w=u++v ∧ traceWalk t h x u z ∧ traceWalk t h z v x := by
  rcases hz with rfl | ⟨e,he,rfl⟩
  · exact ⟨[],w,rfl,rfl,hw⟩
  obtain ⟨u,v,eq⟩ := List.append_of_mem he
  subst w
  obtain ⟨y,a,b⟩ := (trace_join _ _ _ _ _ _).mp hw
  rw [traceWalk] at b
  exact ⟨u,e::v,rfl,b.1 ▸ a,by rw [traceWalk]; exact ⟨rfl,b.2⟩⟩
theorem head_seen (t h : E → V) (x : V) (w : List E) (hw : traceWalk t h x w x) (e : E) (he : e ∈ w) : seenVertex t x w (h e) := by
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
theorem euler_tour (t h : E → V) (xs : List E) (bal : balanced t h xs) (conn : joined t h xs) (x : V) : ∃ w, xs.Perm w ∧ traceWalk t h x w x := by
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
theorem diagram_mass (t : E → V) (b : E → Nat) (f : V → Fin n) (xs : List E) : S (diagramVisits t b f xs) = tot xs (fun e => (b e : Int)) := by
  induction xs with
  | nil => change S (n:=n) (fun _ => 0) = 0; simp [scon]
  | cons e es ih =>
    unfold diagramVisits at *
    simp only [tc,sadd,mass,ih]
theorem diagram_flux (t h : E → V) (b : E → Nat) (f : V → Fin n) (xs : List E) (q : respects t h (fun e => Fin.ofNat n (b e)) f) (p : Fin n) : D (diagramVisits t b f xs) p = flux t h xs (fun v => hit (f v) p) := by
  induction xs with
  | nil => simp [diagramVisits,D,flux]
  | cons e es ih =>
    have he := darc (f (t e)) (b e) p
    rw [← q e] at he
    simp only [diagramVisits,D,flux,tc] at *
    omega
theorem visits_at_least (s v : Fin n) (k : Nat) (hk : 0<k) : hit s v ≤ arc s k v := by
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
theorem diagram_degree [DecidableEq V] (t h : E → V) (b : E → Nat) (xs : List E) (a : balanced t h xs) (pos : ∀ e, 0<b e) (f : V → Fin n) (q : respects t h (fun e => Fin.ofNat n (b e)) f) (v : V) : n * outCount t xs v ≤ tot xs (fun e => (b e : Int)) := by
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
theorem degree_three [DecidableEq V] (t h : E → V) (b : E → Nat) (xs : List E) (a : balanced t h xs) (j : joined t h xs) (pos : ∀ e, 0<b e) (test : simpleTest t h (fun e => Fin.ofNat n (b e))) (bound : tot xs (fun e => (b e : Int)) ≤ 3*(n:Int)) (v : V) : outCount t xs v ≤ 3 := by
  obtain ⟨f,⟨q,_⟩,_⟩ :=
    (consistent_cycles _ _ _ (strong_connected t h xs a j) v).mp test 0
  have u := diagram_degree t h b xs a pos f q v
  have hn : 0 < (n:Int) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [Int.mul_comm] at bound
  by_cases e : outCount t xs v ≤ 3
  · exact e
  have := Int.mul_lt_mul_of_pos_left (show 3 < outCount t xs v by omega) hn
  omega
theorem out_count_eq [DecidableEq V] (t : E → V) (xs : List E) (v : V) : outCount t xs v = ((xs.map t).count v : Int) := by
  induction xs with
  | nil => simp [outCount]
  | cons e es ih =>
    unfold outCount at *
    simp only [tc,List.map_cons,List.count_cons,beq_iff_eq,ih]
    split <;> omega
theorem balance_counts [DecidableEq V] (t h : E → V) (xs : List E) : balanced t h xs ↔ ∀ v, outCount t xs v = outCount h xs v := by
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
theorem cycle_mod (b : E → Nat) (w : List E) : gainSum (fun i => Fin.ofNat n (b i)) w = 0 ↔ n ∣ (w.map b).sum := by
  have e : gainSum (fun i => Fin.ofNat n (b i)) w = Fin.ofNat n (w.map b).sum := by
    induction w with
    | nil => simp [gainSum]
    | cons i w ih =>
      simp only [gainSum,ih,List.map_cons,List.sum_cons]
      apply Fin.ext
      exact (Nat.add_mod _ _ _).symm
  rw [e,Nat.dvd_iff_mod_eq_zero]
  exact ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
theorem cycle_lower (b : E → Nat) (w : List E) (pos : ∀ e, 0 < b e) (ne : w ≠ []) (zero : gainSum (fun i => Fin.ofNat n (b i)) w = 0) : n ≤ (w.map b).sum := by
  apply Nat.le_of_dvd _ ((cycle_mod b w).mp zero)
  cases w with
  | nil => contradiction
  | cons a w => simp only [List.map_cons,List.sum_cons]; have := pos a; omega
def cycleList (t h : E → V) (ws : List (List E)) :=
  ∀ w ∈ ws, w ≠ [] ∧ (w.map t).Nodup ∧ ∃ z, traceWalk t h z w z
theorem cycle_decomposition (t h : E → V) (w : List E) (x : V) (q : traceWalk t h x w x) : ∃ ws : List (List E), w.Perm ws.flatten ∧ cycleList t h ws := by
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
variable {n : Nat} [NeZero n]
def dif (x y : Fin n) : Profile n := fun v => hit x v - hit y v
def stepD (f : Profile n) (a x : Fin n) : Profile n :=
  fun v => f v + (hit x v - hit (x+a) v)
def Bal : List (Fin n) → Profile n → Int
  | [], f => if (List.finRange n).all (fun v => f v == 0) then 1 else 0
  | a::as, f => S (fun x => Bal as (stepD f a x))
omit [NeZero n] in
theorem bal_nil (f : Profile n) :
    Bal [] f = if (∀ x, f x=0) then 1 else 0 := by
  simp [Bal,List.all_eq_true,List.mem_finRange]
theorem bal_rot (as : List (Fin n)) (f : Profile n) (t : Fin n) : Bal as (rot t f) = Bal as f := by
  induction as generalizing f with
  | nil =>
    have e : (∀ x, rot t f x = 0) ↔ (∀ x, f x = 0) := by
      constructor
      · intro h x
        simpa [rot] using h (x + inv t)
      · exact fun h x => h (x+t)
    simp only [bal_nil,e]
  | cons a as ih =>
    have he (s : Fin n) : stepD (rot t f) a s = rot t (stepD f a (s+t)) := by
      funext x
      have eq (i j : Fin n) : hit (i+t) (j+t) = hit i j := by
        simp only [hit,move i t (j+t),cancel]
      simp only [stepD,rot,eq]
      rw [assoc,comm t a,← assoc,eq]
    rw [Bal,Bal,← shift t (fun s => Bal as (stepD f a s))]
    simp only [he,ih]
omit [NeZero n] in
theorem bal_zero (as : List (Fin n)) (f : Profile n) (x : Fin n) (h : (as.length:Int) < f x) : Bal as f = 0 := by
  induction as generalizing f with
  | nil =>
    rw [bal_nil,ite_eq_right]
    intro a
    simp at h
    have := a x
    omega
  | cons a as ih =>
    have e (s) : Bal as (stepD f a s) = 0 := by
      apply ih
      simp only [List.length_cons] at h
      unfold stepD hit
      split <;> split <;> omega
    simp only [Bal,e,scon,Int.mul_zero]
omit [NeZero n] in
theorem step_comm (f : Profile n) (a b s t : Fin n) : stepD (stepD f a s) b t = stepD (stepD f b t) a s := by
  funext x
  unfold stepD
  omega
def diffB (as : List (Fin n)) (f : Profile n) (a : Fin n) :=
  Bal as (stepD f a (inv a)) - Bal as (stepD f a 0)
theorem bal_strip (a : Fin n) (as : List (Fin n)) (f : Profile n) : f 0 * Bal (a::as) f = diffB as f a + S (fun s => stepD f a s 0 * Bal as (stepD f a s)) := by
  have e (s : Fin n) : hit (s+a) 0 = hit s (inv a) := by
    simp only [hit,move,Fin.zero_add]
  have z (s : Fin n) : stepD f a s 0 = f 0 + (hit s 0 - hit s (inv a)) := by
    rw [stepD,e]
  simp only [z,Int.add_mul,Int.sub_mul,sadd,smul,ssub,pick,Bal,diffB]
  omega
theorem diff_sum (as : List (Fin n)) (f : Profile n) (a b : Fin n) : S (fun s => diffB as (stepD f a s) b) = diffB (a::as) f b := by
  simp only [diffB,step_comm f a,ssub,Bal]
theorem con_one (f : Profile n) (a : Fin n) : f 0 * Bal [a] f = diffB [] f a := by
  rw [bal_strip]
  have e (s : Fin n) : stepD f a s 0 * Bal [] (stepD f a s) = 0 := by
    rw [bal_nil]
    split
    · rename_i e
      rw [e,Int.zero_mul]
    · rw [Int.mul_zero]
  simp only [e,scon,Int.mul_zero,Int.add_zero]
theorem con_two (f : Profile n) (a b : Fin n) : f 0 * Bal [a,b] f = diffB [b] f a + diffB [a] f b := by
  rw [bal_strip]
  simp only [con_one,diff_sum]
theorem con_three (f : Profile n) (a b c : Fin n) : f 0 * Bal [a,b,c] f = diffB [b,c] f a + diffB [a,c] f b + diffB [a,b] f c := by
  rw [bal_strip]
  simp only [con_two,sadd,diff_sum,Int.add_assoc]
theorem con_four (f : Profile n) (a b c d : Fin n) : f 0 * Bal [a,b,c,d] f = diffB [b,c,d] f a + diffB [a,c,d] f b + diffB [a,b,d] f c + diffB [a,b,c] f d := by
  rw [bal_strip]
  simp only [con_three,sadd,diff_sum,Int.add_assoc]
theorem inv_ne {a : Fin n} (ha : a ≠ 0) : inv a ≠ 0 := by
  intro h
  have := ai a
  rw [h,Fin.add_zero] at this
  contradiction
theorem bal_in (as : List (Fin n)) (a b : Fin n) : Bal as (stepD (dif 0 a) b (inv b)) = Bal as (dif 0 (a+b)) := by
  rw [← bal_rot as (dif 0 (a+b)) b]
  congr 1
  funext v
  have q : hit 0 (v+b) = hit (inv b) v := by
    have p : 0=v+b ↔ inv b=v := by rw [eq_comm,move,Fin.zero_add,eq_comm]
    simp only [hit,p]
  have e : hit (a+b) (v+b) = hit a v := by simp only [hit,move a b,cancel]
  simp only [stepD,dif,rot,comm (inv b) b,ai,q,e]
  omega
theorem dif_at {a : Fin n} (h : a ≠ 0) : dif 0 a 0 = 1 := by simp [dif,hit,h]
theorem bal_one (x y e : Fin n) (he : e ≠ 0) (eq : y+e=x) : Bal [e] (dif x y) = 1 := by
  have ne : x ≠ y := by
    intro h
    have := (move _ _ _).mp ((comm _ _).trans (eq.trans h))
    exact he (this.trans (ai _))
  have q (s : Fin n) : Bal [] (stepD (dif x y) e s) = hit s y * 1 := by
    rw [bal_nil]
    by_cases h : s=y
    · subst s
      have z (i : Fin n) : stepD (dif x y) e y i = 0 := by unfold stepD dif; rw [eq]; omega
      simp [z,hit]
    · have z : ¬ ∀ i, stepD (dif x y) e s i = 0 := by
        intro u
        have v := u y
        simp only [stepD,dif,hit,ne,h,ite_false,ite_true] at v
        split at v <;> omega
      simp [z,hit,h]
  rw [Bal]
  simp only [q]
  exact pick y (fun _ => 1)
theorem out_lower (a b : Fin n) (ha : a ≠ 0) (hb : b ≠ 0) : stepD (dif 0 a) b 0 0 = 2 := by simp [stepD,dif,hit,ha,hb]
theorem bal_three (a b c : Fin n) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (eq : a+b+c=0) : Bal [b,c] (dif 0 a) = 2 := by
  have x := con_two (dif 0 a) b c
  have eq' : a+c+b=0 := by rw [assoc,comm c,← assoc,eq]
  have z (u v : Fin n) (hu : u ≠ 0) :
      Bal [v] (stepD (dif 0 a) u 0) = 0 := by
    apply bal_zero _ _ 0
    rw [out_lower a u ha hu]
    simp
  rw [dif_at ha,Int.one_mul,diffB,diffB,bal_in,bal_in,bal_one _ _ _ hc eq,
    bal_one _ _ _ hb eq',z _ _ hb,z _ _ hc] at x
  omega
omit [NeZero n] in
theorem switch_fin (a b c : Fin n) : a+(b+c)=b+(a+c) := by rw [← assoc,comm a,assoc]
def squareD (a b c d : Fin n) : Profile n :=
  fun v => (hit (inv c) v + hit (inv d) v) - (hit a v + hit b v)
def meetsD (a b c d : Fin n) : Int :=
  if a+c=0 ∨ a+d=0 ∨ b+c=0 ∨ b+d=0 then 1 else 0
theorem oppositeD (a b : Fin n) : a+b=0 ↔ a=inv b := by rw [move,Fin.zero_add]
theorem square_yes (a b c d e : Fin n) (s : a+b+c+d+e=0) (h : a+c=0 ∨ a+d=0 ∨ b+c=0 ∨ b+d=0) : ∃ x y, squareD a b c d = dif x y ∧ y+e=x := by
  have aux (u v w z : Fin n) (q : u+v+w+z+e=0) (p : u+w=0) :
      v+e=inv z := by
    apply (oppositeD _ _).mp
    have l : u+w+(v+e+z)=0 := by
      rw [← q]
      simp only [comm,switch_fin]
    rwa [p,Fin.zero_add] at l
  rcases h with h|h|h|h
  · refine ⟨inv d,b,?_,aux a b c d s h⟩
    funext v
    rw [squareD,dif,(oppositeD _ _).mp h]
    omega
  · refine ⟨inv c,b,?_,aux a b d c (by simpa only [assoc,comm,switch_fin] using s) h⟩
    funext v
    rw [squareD,dif,(oppositeD _ _).mp h]
    omega
  · refine ⟨inv d,a,?_,aux b a c d (by simpa only [assoc,comm,switch_fin] using s) h⟩
    funext v
    rw [squareD,dif,(oppositeD _ _).mp h]
    omega
  · refine ⟨inv c,a,?_,aux b a d c (by simpa only [assoc,comm,switch_fin] using s) h⟩
    funext v
    rw [squareD,dif,(oppositeD _ _).mp h]
    omega
theorem square_no (a b c d : Fin n) (h : ¬(a+c=0 ∨ a+d=0 ∨ b+c=0 ∨ b+d=0)) : 0 < squareD a b c d (inv c) ∧ 0 < squareD a b c d (inv d) ∧ (inv c=inv d → squareD a b c d (inv c)=2) := by
  simp only [oppositeD,not_or] at h
  simp only [squareD,hit,h.1,h.2.1,h.2.2.1,h.2.2.2,ite_false,ite_true]
  grind
theorem square_nil (a b c d : Fin n) (s : a+b+c+d=0) : Bal [] (squareD a b c d) = meetsD a b c d := by
  unfold meetsD
  split
  · rename_i h
    obtain ⟨x,y,eq,e⟩ := square_yes a b c d 0 (by rwa [Fin.add_zero]) h
    rw [Fin.add_zero] at e
    rw [eq,bal_nil]
    simp [dif,e]
  · rename_i h
    apply bal_zero _ _ (inv c)
    simpa using (square_no _ _ _ _ h).1
theorem square_one (a b c d e : Fin n) (he : e ≠ 0) (s : a+b+c+d+e=0) : Bal [e] (squareD a b c d) = meetsD a b c d := by
  unfold meetsD
  split
  · rename_i h
    obtain ⟨x,y,eq,p⟩ := square_yes a b c d e s h
    rw [eq,bal_one _ _ _ he p]
  · rename_i h
    obtain ⟨hc,hd,hcd⟩ := square_no _ _ _ _ h
    have u (x) : Bal [] (stepD (squareD a b c d) e x) = 0 := by
      rw [bal_nil,ite_eq_right]
      intro g
      have l := g (inv c)
      have r := g (inv d)
      unfold stepD hit at l r
      grind
    rw [Bal]
    simp only [u,scon,Int.mul_zero]
theorem two_in (a b c d : Fin n) : stepD (stepD (stepD (dif 0 a) b 0) c (inv c)) d (inv d) = squareD a b c d := by
  funext v
  simp only [stepD,dif,squareD,Fin.zero_add,comm (inv c) c,comm (inv d) d,ai]
  omega
theorem sub_nilD (x y : Int) : y=0 → x-y=x := by omega
theorem diff_in (as : List (Fin n)) (a b c d : Fin n) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (l : as.length ≤ 1) : diffB as (stepD (stepD (dif 0 a) b 0) c (inv c)) d = Bal as (squareD a b c d) := by
  rw [diffB,two_in]
  apply sub_nilD
  apply bal_zero _ _ 0
  simp only [stepD,dif,Fin.zero_add,comm (inv c) c,ai,hit,ha,hb,hd,inv_ne hc,ite_false,ite_true]
  omega
theorem two_out (as : List (Fin n)) (a b c : Fin n) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (l : as.length ≤ 2) : diffB as (stepD (dif 0 a) b 0) c = Bal as (stepD (stepD (dif 0 a) b 0) c (inv c)) := by
  rw [diffB]
  apply sub_nilD
  apply bal_zero _ _ 0
  simp only [stepD,dif,Fin.zero_add,hit,ha,hb,hc,ite_false,ite_true]
  omega
theorem fork_pos (a b c : Fin n) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : stepD (stepD (dif 0 a) b 0) c (inv c) 0 = 1 := by
  simp [stepD,dif,hit,ha,hb,inv_ne hc,comm (inv c) c]
theorem meet_sym (a b c d : Fin n) : meetsD a b c d = meetsD a b d c := by
  unfold meetsD
  grind
theorem fork_four (a b c d : Fin n) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (s : a+b+c+d=0) : Bal [c,d] (stepD (dif 0 a) b 0) = meetsD a b c d := by
  have aux (u v : Fin n) (hu : u ≠ 0) (hv : v ≠ 0) (e : a+b+u+v=0) :
      diffB [v] (stepD (dif 0 a) b 0) u = meetsD a b u v := by
    have h := con_one (stepD (stepD (dif 0 a) b 0) u (inv u)) v
    rw [two_out _ _ _ _ ha hb hu (by simp)]
    rwa [fork_pos _ _ _ ha hb hu,Int.one_mul,diff_in _ _ _ _ _ ha hb hu hv (by simp),
      square_nil _ _ _ _ e] at h
  have h := con_two (stepD (dif 0 a) b 0) c d
  rw [out_lower _ _ ha hb,aux c d hc hd s,aux d c hd hc (by simpa only [assoc,comm,switch_fin] using s),
    meet_sym a b d c] at h
  omega
theorem fork_five (a b c d e : Fin n) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (s : a+b+c+d+e=0) : Bal [c,d,e] (stepD (dif 0 a) b 0) = meetsD a b c d + meetsD a b c e + meetsD a b d e := by
  have aux (u v w : Fin n) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (eq : a+b+u+v+w=0) :
      diffB [v,w] (stepD (dif 0 a) b 0) u = meetsD a b u v + meetsD a b u w := by
    have h := con_two (stepD (stepD (dif 0 a) b 0) u (inv u)) v w
    rw [two_out _ _ _ _ ha hb hu (by simp)]
    rwa [fork_pos _ _ _ ha hb hu,Int.one_mul,diff_in _ _ _ _ _ ha hb hu hv (by simp),
      diff_in _ _ _ _ _ ha hb hu hw (by simp),square_one _ _ _ _ _ hw eq,
      square_one _ _ _ _ _ hv (by simpa only [assoc,comm,switch_fin] using eq)] at h
  have h := con_three (stepD (dif 0 a) b 0) c d e
  rw [out_lower _ _ ha hb,aux c d e hc hd he s,
    aux d c e hd hc he (by simpa only [assoc,comm,switch_fin] using s),
    aux e c d he hc hd (by simpa only [assoc,comm,switch_fin] using s),
    meet_sym a b d c,meet_sym a b e c,meet_sym a b e d] at h
  omega
def opp (x y : Fin n) : Int := if x+y=0 then 1 else 0
theorem opp_sym (a b : Fin n) : opp a b = opp b a := by unfold opp; rw [comm]
theorem balancing_pair (a b c d : Fin n) (eq : a+b+c+d=0) : a+b=0 ↔ c+d=0 := by
  rw [assoc (a+b)] at eq
  constructor
  · intro h
    rwa [h,Fin.zero_add] at eq
  · intro h
    rwa [h,Fin.add_zero] at eq
theorem meet_four (a b c d : Fin n) (s : a+b+c+d=0) : meetsD a b c d = opp b c + opp b d - opp b c * opp b d := by
  have p := balancing_pair a c b d (by simpa only [assoc,comm,switch_fin] using s)
  have q := balancing_pair a d b c (by simpa only [assoc,comm,switch_fin] using s)
  unfold meetsD opp
  simp only [p,q]
  grind
theorem bal_flat (b : Fin n) (bs : List (Fin n)) : Bal (b::bs) (dif 0 0) = n * Bal bs (dif 0 b) := by
  have u (x : Fin n) : Bal bs (stepD (dif 0 0) b x) = Bal bs (dif 0 b) := by
    rw [← bal_rot bs _ x]
    have p (i j : Fin n) : hit (i+x) (j+x) = hit i j := by
      simp only [hit,move i x,cancel]
    have q (v : Fin n) : hit x (v+x) = hit 0 v := by simpa using p 0 v
    congr 1
    funext v
    simp only [rot,stepD,dif,Int.sub_self,Int.zero_add,comm x b,p,q]
  rw [Bal]
  simp only [u,scon]
theorem glue_four (a b c d : Fin n) (hc : c ≠ 0) (hd : d ≠ 0) (s : a+b+c+d=0) : Bal [c,d] (dif 0 (a+b)) = 2 + ((n:Int)-2) * opp c d := by
  by_cases h : a+b=0
  · have p := (balancing_pair _ _ _ _ s).mp h
    rw [h,bal_flat,bal_one _ _ _ hd p,opp,ite_eq_left p]
    omega
  · have p : c+d ≠ 0 := mt (balancing_pair _ _ _ _ s).mpr h
    rw [bal_three _ _ _ h hc hd s]
    simp [opp,p]
def Q4 (n : Nat) (x y z : Int) := 6 + ((n:Int)-4)*(x+y+z) + x*y + x*z + y*z
theorem bal_four (a b c d : Fin n) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (s : a+b+c+d=0) : Bal [b,c,d] (dif 0 a) = Q4 n (opp b c) (opp b d) (opp c d) := by
  have h := con_three (dif 0 a) b c d
  have aux (u v w : Fin n) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (e : a+u+v+w=0) :
      diffB [v,w] (dif 0 a) u =
      2+((n:Int)-2)*opp v w - (opp u v + opp u w - opp u v * opp u w) := by
    rw [diffB,bal_in,glue_four _ _ _ _ hv hw e,fork_four _ _ _ _ ha hu hv hw e,meet_four _ _ _ _ e]
  rw [dif_at ha,Int.one_mul,aux b c d hb hc hd s,
    aux c b d hc hb hd (by simpa only [assoc,comm,switch_fin] using s),
    aux d b c hd hb hc (by simpa only [assoc,comm,switch_fin] using s),
    opp_sym c b,opp_sym d b,opp_sym d c] at h
  rw [h,Q4]
  grind
theorem opp_idem (a b : Fin n) : opp a b * opp a b = opp a b := by
  unfold opp
  split <;> decide
theorem disjointD (a b c d e : Fin n) (he : e ≠ 0) (s : a+b+c+d+e=0) : a+b=0 → c+d≠0 := by
  intro h q
  rw [assoc (a+b) c d,h,q,Fin.zero_add,Fin.zero_add] at s
  contradiction
theorem opp_disjoint (a b c d e : Fin n) (he : e ≠ 0) (s : a+b+c+d+e=0) : opp a b * opp c d = 0 := by
  have p := disjointD a b c d e he s
  unfold opp
  grind
def Qcross (x y z w : Int) := x+y+z+w - x*y - x*z - y*w - z*w
theorem meet_five (a b c d e : Fin n) (he : e ≠ 0) (s : a+b+c+d+e=0) : meetsD a b c d = Qcross (opp a c) (opp a d) (opp b c) (opp b d) := by
  have p := disjointD a c b d e he (by simpa only [assoc,comm,switch_fin] using s)
  have q := disjointD a d b c e he (by simpa only [assoc,comm,switch_fin] using s)
  unfold Qcross meetsD opp
  grind
theorem glue_five (a b c d e : Fin n) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (s : a+b+c+d+e=0) : Bal [c,d,e] (dif 0 (a+b)) = (2*(n:Int)-6)*opp a b + Q4 n (opp c d) (opp c e) (opp d e) := by
  by_cases h : a+b=0
  · have p := disjointD a b c d e he s h
    have q := disjointD a b c e d hd (by simpa only [assoc,comm,switch_fin] using s) h
    have r := disjointD a b d e c hc (by simpa only [assoc,comm,switch_fin] using s) h
    rw [h,Fin.zero_add] at s
    rw [h,bal_flat,bal_three _ _ _ hc hd he s]
    simp [Q4,opp,h,p,q,r]
    omega
  · rw [bal_four _ _ _ _ h hc hd he s]
    simp [opp,h]
def Qbranch (n : Nat) (ab cd ce de ac ad ae bc bd be : Int) :=
  (2*(n:Int)-6)*ab + Q4 n cd ce de -
    (Qcross ac ad bc bd + Qcross ac ae bc be + Qcross ad ae bd be)
def scoreD (n : Nat) (p : Int) : Int := 24 + (2*(n:Int)-12)*p + p*(p-1)
set_option maxHeartbeats 2000000 in
theorem combine_five (n : Nat) (ab ac ad ae bc bd be cd ce de : Int) (sab : ab*ab=ab) (sac : ac*ac=ac) (sad : ad*ad=ad) (sae : ae*ae=ae) (sbc : bc*bc=bc) (sbd : bd*bd=bd) (sbe : be*be=be) (scd : cd*cd=cd) (sce : ce*ce=ce) (sde : de*de=de) (zabcd : ab*cd=0) (zabce : ab*ce=0) (zabde : ab*de=0) (zacbd : ac*bd=0) (zacbe : ac*be=0) (zacde : ac*de=0) (zadbc : ad*bc=0) (zadbe : ad*be=0) (zadce : ad*ce=0) (zaebc : ae*bc=0) (zaebd : ae*bd=0) (zaecd : ae*cd=0) (zbcde : bc*de=0) (zbdce : bd*ce=0) (zbecd : be*cd=0) : Qbranch n ab cd ce de ac ad ae bc bd be + Qbranch n ac bd be de ab ad ae bc cd ce + Qbranch n ad bc be ce ab ac ae bd cd de + Qbranch n ae bc bd cd ab ac ad be ce de = scoreD n (ab+ac+ad+ae+bc+bd+be+cd+ce+de) := by
  unfold Qbranch Q4 Qcross scoreD
  grind
theorem branch_five (a b c d e : Fin n) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (s : a+b+c+d+e=0) : diffB [c,d,e] (dif 0 a) b = Qbranch n (opp a b) (opp c d) (opp c e) (opp d e) (opp a c) (opp a d) (opp a e) (opp b c) (opp b d) (opp b e) := by
  rw [diffB,bal_in,glue_five _ _ _ _ _ hc hd he s,fork_five _ _ _ _ _ ha hb hc hd he s,
    meet_five _ _ _ _ _ he s,meet_five _ _ _ _ _ hd (by simpa only [assoc,comm,switch_fin] using s),
    meet_five _ _ _ _ _ hc (by simpa only [assoc,comm,switch_fin] using s)]
  rfl
def P5 (a b c d e : Fin n) :=
  opp a b+opp a c+opp a d+opp a e+opp b c+opp b d+opp b e+opp c d+opp c e+opp d e
set_option maxHeartbeats 2000000 in
theorem bal_five (a b c d e : Fin n) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (s : a+b+c+d+e=0) : Bal [b,c,d,e] (dif 0 a) = scoreD n (P5 a b c d e) := by
  have h := con_four (dif 0 a) b c d e
  rw [dif_at ha,Int.one_mul,
    branch_five _ _ _ _ _ ha hb hc hd he s,
    branch_five _ _ _ _ _ ha hc hb hd he (by simpa only [assoc,comm,switch_fin] using s),
    branch_five _ _ _ _ _ ha hd hb hc he (by simpa only [assoc,comm,switch_fin] using s),
    branch_five _ _ _ _ _ ha he hb hc hd (by simpa only [assoc,comm,switch_fin] using s),
    opp_sym c b,opp_sym d b,opp_sym e b,opp_sym d c,opp_sym e c,opp_sym e d] at h
  rw [h,P5]
  exact combine_five n (opp a b) (opp a c) (opp a d) (opp a e) (opp b c) (opp b d) (opp b e) (opp c d) (opp c e) (opp d e)
    (opp_idem a b)
    (opp_idem a c)
    (opp_idem a d)
    (opp_idem a e)
    (opp_idem b c)
    (opp_idem b d)
    (opp_idem b e)
    (opp_idem c d)
    (opp_idem c e)
    (opp_idem d e)
    (opp_disjoint a b c d e he s)
    (opp_disjoint a b c e d hd (by simpa only [assoc,comm,switch_fin] using s))
    (opp_disjoint a b d e c hc (by simpa only [assoc,comm,switch_fin] using s))
    (opp_disjoint a c b d e he (by simpa only [assoc,comm,switch_fin] using s))
    (opp_disjoint a c b e d hd (by simpa only [assoc,comm,switch_fin] using s))
    (opp_disjoint a c d e b hb (by simpa only [assoc,comm,switch_fin] using s))
    (opp_disjoint a d b c e he (by simpa only [assoc,comm,switch_fin] using s))
    (opp_disjoint a d b e c hc (by simpa only [assoc,comm,switch_fin] using s))
    (opp_disjoint a d c e b hb (by simpa only [assoc,comm,switch_fin] using s))
    (opp_disjoint a e b c d hd (by simpa only [assoc,comm,switch_fin] using s))
    (opp_disjoint a e b d c hc (by simpa only [assoc,comm,switch_fin] using s))
    (opp_disjoint a e c d b hb (by simpa only [assoc,comm,switch_fin] using s))
    (opp_disjoint b c d e a ha (by simpa only [assoc,comm,switch_fin] using s))
    (opp_disjoint b d c e a ha (by simpa only [assoc,comm,switch_fin] using s))
    (opp_disjoint b e c d a ha (by simpa only [assoc,comm,switch_fin] using s))
theorem flat_count (f : Profile n) (m : S f = 2*(n:Int)) : exactTwo f = Bal [] (D f) := by
  have h : (∀ x, f x = 2) ↔ ∀ x, D f x = 0 := by
    constructor
    · intro q x
      rw [D,q,q,Int.sub_self]
    · intro q x
      have p : f = fun _ => f x := by
        funext y
        simpa only [← assoc,ai,Fin.zero_add] using flat f q x (inv x+y)
      rw [p,scon,Int.mul_comm 2] at m
      exact Int.eq_of_mul_eq_mul_left (by exact_mod_cast NeZero.ne n) m
  simp only [two_spec,bal_nil,h]
theorem cover_balance (as : List Nat) (f : Profile n) (m : S f + (as.sum:Int) = 2*(n:Int)+1) : placements as f = Bal (as.map (Fin.ofNat n) ++ [Fin.ofNat n (n-1)]) (D f) := by
  induction as generalizing f with
  | nil =>
    simp at m
    rw [placements,← completion _ m,C,List.map_nil,List.nil_append,Bal,
      ← shift 1 (fun t => Bal [] (stepD (D f) (Fin.ofNat n (n-1)) t))]
    congr 1
    funext t
    have u : D (put f none t) = stepD (D f) (Fin.ofNat n (n-1)) (t+1) := by
      funext x
      have v := darc (t+1) (n-1) x
      rw [D,complement,complement] at v
      simp only [stepD,D,put,tile]
      omega
    rw [C,flat_count,u]
    rw [mass_put,sign,len,m]
    omega
  | cons a as ih =>
    rw [placements,List.map_cons,List.cons_append,Bal]
    congr 1
    funext t
    rw [ih]
    · congr 1
      funext v
      have h := darc t a v
      simp only [stepD,D] at *
      omega
    · rw [sadd,mass]
      simp only [List.sum_cons,Int.natCast_add] at m
      omega
theorem mod_addD (a b : Nat) : Fin.ofNat n a + Fin.ofNat n b = Fin.ofNat n (a+b) := by
  exact Fin.ext (Nat.add_mod _ _ _).symm
theorem nzD {a : Nat} (h : 0<a ∧ a<n) : Fin.ofNat n a ≠ 0 := by
  intro q
  have e : a%n=0 := congrArg Fin.val q
  rw [Nat.mod_eq_of_lt h.2] at e
  omega
theorem opp_nat (a b : Nat) (ha : 0<a ∧ a<n) (hb : 0<b ∧ b<n) :
    opp (Fin.ofNat n a) (Fin.ofNat n b) = if a+b=n then 1 else 0 := by
  rw [opp,mod_addD]
  have eq : Fin.ofNat n (a+b) = 0 ↔ a+b=n := by
    constructor
    · intro h
      have e : (a+b)%n=0 := congrArg Fin.val h
      by_cases p : a+b<n
      · rw [Nat.mod_eq_of_lt p] at e
        omega
      · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at e
        omega
    · intro e
      rw [e]
      exact Fin.ext (Nat.mod_self _)
  simp only [eq]
theorem four_count (n : Nat) [NeZero n] (a b c d : Nat) (ha : 0<a ∧ a<n) (hb : 0<b ∧ b<n) (hc : 0<c ∧ c<n) (hd : 0<d ∧ d<n) (s : a+b+c+d=2*n+1) : placements [b,c,d] (arc (0:Fin n) a) = score n (pairs n a b c d) := by
  have he : 0<n-1 ∧ n-1<n := by omega
  have e : D (arc (0:Fin n) a) = dif 0 (Fin.ofNat n a) := by
    funext v
    rw [darc,dif,Fin.zero_add]
  have m : S (arc (0 : Fin n) a) + (([b,c,d].sum:Nat):Int) = 2*(n:Int)+1 := by
    rw [mass]
    simp only [List.sum_cons,List.sum_nil]
    omega
  have t : Fin.ofNat n a + Fin.ofNat n b + Fin.ofNat n c + Fin.ofNat n d +
      Fin.ofNat n (n-1) = 0 := by
    simp only [mod_addD,show a+b+c+d+(n-1)=3*n by omega]
    exact Fin.ext (Nat.mul_mod_left _ _)
  rw [cover_balance _ _ m,e]
  simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append]
  rw [bal_five _ _ _ _ _ (nzD ha) (nzD hb) (nzD hc) (nzD hd) (nzD he) t]
  have one (x : Nat) (hx : 0<x ∧ x<n) :
      opp (Fin.ofNat n x) (Fin.ofNat n (n-1)) = if x=1 then 1 else 0 := by
    rw [opp_nat _ _ hx he]
    split <;> split <;> omega
  have p : P5 (Fin.ofNat n a) (Fin.ofNat n b) (Fin.ofNat n c) (Fin.ofNat n d)
      (Fin.ofNat n (n-1)) = (pairs n a b c d:Int) := by
    rw [P5,one _ ha,one _ hb,one _ hc,one _ hd,opp_nat _ _ ha hb,opp_nat _ _ ha hc,
      opp_nat _ _ ha hd,opp_nat _ _ hb hc,opp_nat _ _ hb hd,opp_nat _ _ hc hd]
    have u (P : Prop) [Decidable P] : ((if P then 1 else 0 : Nat):Int) =
        (if P then 1 else 0) := by split <;> rfl
    simp only [pairs,Int.natCast_add,u]
    omega
  rw [p]
  rfl
theorem four_extremes (n : Nat) [NeZero n] (a b c d : Nat)
    (ha : 0<a ∧ a<n) (hb : 0<b ∧ b<n) (hc : 0<c ∧ c<n) (hd : 0<d ∧ d<n)
    (s : a+b+c+d=2*n+1) :
    let p := pairs n a b c d
    let x := placements [b,c,d] (arc (0:Fin n) a)
    (n=3 → x=12 ∧ p=4) ∧ (n=4 → x=18 ∧ p=3) ∧
    (n=5 → (x=22 ∧ p=2) ∨ (x=24 ∧ p=3)) ∧
    (n=6 → (x=24 ∧ p=1) ∨ (x=26 ∧ p=2) ∨ (x=30 ∧ p=3)) ∧
    (7≤n → 24 ≤ x ∧ x ≤ 6*(n:Int)-6 ∧
      (x=24 ↔ p=0) ∧ (x=6*(n:Int)-6 ↔ p=3)) := by
  rw [four_count _ _ _ _ _ ha hb hc hd s]
  obtain ⟨q,r,t⟩ := score_range n a b c d ha hb hc hd s
  have u := pair_range n a b c d ha hb hc hd s
  exact ⟨fun h => ⟨q h,by omega⟩,fun h => ⟨r h,by omega⟩,t⟩
theorem four_witness (n : Nat) [NeZero n] : placements [2,2,2] (arc (0 : Fin 3) 1) = 12 ∧ placements [2,3,4] (arc (0 : Fin 5) 2) = 22 ∧ placements [3,3,5] (arc (0 : Fin 6) 2) = 24 ∧ (4≤n → placements [2,n-1,n-1] (arc (0:Fin n) 1) = 6*(n:Int)-6) ∧ (7≤n → placements [3,n-4,n-1] (arc (0:Fin n) 3) = 24) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [four_count _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    decide
  · rw [four_count _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    decide
  · rw [four_count _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    decide
  · intro h
    rw [four_count _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
      (score_witness n).1 h,score]
    simp
    omega
  · intro h
    rw [four_count _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
      (score_witness n).2.1 h,score]
    simp
theorem balance_moves (t : Nat) (h : 3 ≤ t) [NeZero (2*t)] : placements [t,t,t+2] (arc (0:Fin (2*t)) (t-1)) < placements [t-1,t+1,t+2] (arc (0:Fin (2*t)) (t-1)) ∧ placements [t,t+1,t+1] (arc (0:Fin (2*t)) (t-1)) < placements [t,t,t+1] (arc (0:Fin (2*t)) t) := by
  rw [four_count _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
    four_count _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
    four_count _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
    four_count _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]
  exact score_moves t h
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
theorem ready_iff (a : Times) (xs : List Nat) (t x : Nat) : x ∈ readyD a xs t ↔ x ∈ xs ∧ a x ≤ t := by simp [readyD]
theorem schedule_iff (a : Times) (xs ts ys : List Nat) (sz : xs.length=ts.length) : ys ∈ schedules a xs ts ↔ ys.Perm xs ∧ allowedD a ys ts := by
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
theorem ready_delete (a : Times) (xs : List Nat) (x t : Nat) (hx : x∈xs) (h : a x≤t) : (readyD a xs t).length=(readyD a (xs.erase x) t).length+1 := by
  have p := (List.perm_cons_erase hx).filter (fun y => decide (a y ≤ t))
  simpa only [readyD,List.filter_cons,decide_eq_true h,ite_true,List.length_cons] using p.length_eq
theorem rooms_delete (a : Times) (xs : List Nat) (ts : List Nat) (x i : Nat) (hx : x ∈ xs) (h : ∀ t ∈ ts, a x ≤ t) : rooms a (xs.erase x) i ts = rooms a xs (i+1) ts := by
  induction ts generalizing i with
  | nil => rfl
  | cons t ts ih =>
    rw [rooms,rooms,ih _ (fun u g => h u (by simp [g])),ready_delete a xs x t hx (h _ (by simp))]
    simp
def prefixOK (a : Times) (xs : List Nat) (i : Nat) : List Nat → Prop
  | [] => True
  | t::ts => i < (readyD a xs t).length ∧ prefixOK a xs (i+1) ts
theorem prefix_delete (a : Times) (xs ts : List Nat) (x i : Nat) (hx : x ∈ xs) (h : ∀ t ∈ ts, a x ≤ t) : prefixOK a (xs.erase x) i ts ↔ prefixOK a xs (i+1) ts := by
  induction ts generalizing i with
  | nil => exact Iff.rfl
  | cons t ts ih =>
    rw [prefixOK,prefixOK,ih _ (fun u g => h u (by simp [g])),ready_delete a xs x t hx (h _ (by simp))]
    simp
theorem schedule_prefix (a : Times) (xs ts ys : List Nat) (o : orderedD ts) (m : ys ∈ schedules a xs ts) : prefixOK a xs 0 ts := by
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
theorem schedule_size (a : Times) (xs ts : List Nat) (o : orderedD ts) (p : prefixOK a xs 0 ts) : (schedules a xs ts).length = multiplicity (rooms a xs 0 ts) := by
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
theorem schedule_nodup (a : Times) (xs ts : List Nat) (q : xs.Nodup) : (schedules a xs ts).Nodup := by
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
theorem schedule_contacts (a : Times) (xs ts ys : List Nat) (o : orderedD ts) (sz : xs.length=ts.length) (m : ys ∈ schedules a xs ts) : contactsD a ys ts = (rooms a xs 0 ts).sum := by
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
theorem clk_step (r x : Fin n) (j : Nat) : clk r (x+Fin.ofNat n j)=(clk r x+j)%n := by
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
theorem clk_unwrap (r x : Fin n) (k : Nat) (a : arc x k (r+inv 1) = 0) : clk r x + k < n := by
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
theorem unwrap_list (r : Fin n) (w : Walks n) (a : visits w (r+inv 1)=0) : ∀ p ∈ w, clk r p.1 + p.2 < n := by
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
theorem common_cut (xs : List Nat) (A : Nat → Fin n) (B : List (Fin n)) (s : Nat) (hs : s<n) (ok : ∃ ys w, recordD xs A B s ys w) : ∃ r, ∀ ys w, recordD xs A B s ys w → ∀ p ∈ w, clk r p.1+p.2<n := by
  obtain ⟨ys,w,p,q,h,m⟩ := ok
  obtain ⟨r,z⟩ := vacantD w (by omega)
  refine ⟨r,?_⟩
  rintro us v ⟨p',q',h',m'⟩
  have eq : visits v = visits w := by
    apply same_flow _ _ (by rw [visits_mass,visits_mass,m,m'])
    intro i
    rw [visits_flow,visits_flow,q,q',h,h',ticks_perm ((p'.trans p.symm).map A)]
  exact unwrap_list _ _ (by rwa [eq])
theorem unwrap_record (A : Nat → Fin n) (r : Fin n) (ys : List Nat) (w : Walks n) (e : w.map Prod.fst=ys.map A) (h : ∀ p ∈ w, clk r p.1+p.2<n) : orderedWalk (clk r ∘ A) ys ((ends w).map (clk r)) (w.map Prod.snd) := by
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
theorem walk_totalD (a : Times) (ys ts gs : List Nat) (q : orderedWalk a ys ts gs) : (ys.map a).sum+gs.sum=ts.sum ∧ allowedD a ys ts ∧ ys.length=ts.length := by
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
theorem timeline (A : Nat → Fin n) (r : Fin n) (ys : List Nat) (B : List (Fin n)) (p : allowedD (clk r ∘ A) ys (B.map (clk r))) : ∃ w : Walks n, w.map Prod.fst=ys.map A ∧ ends w=B ∧ (ys.map (clk r ∘ A)).sum + span w = (B.map (clk r)).sum := by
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
theorem walk_unique (r : Fin n) (w v : Walks n) (a : ∀ p ∈ w, clk r p.1+p.2<n) (b : ∀ p ∈ v, clk r p.1+p.2<n) (same : w.map Prod.fst=v.map Prod.fst) (e : ends w=ends v) : w=v := by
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
theorem pool_exact (xs : List Nat) (A : Nat → Fin n) (B : List (Fin n)) (s : Nat) (hs : s<n) (ok : ∃ ys w, recordD xs A B s ys w) : ∃ r, ∀ ys, (ys ∈ schedules (clk r ∘ A) xs (B.map (clk r)) ↔ ∃ w, recordD xs A B s ys w ∧ ∀ v, recordD xs A B s ys v → v=w) := by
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
theorem closed_clock (r : Fin n) (p : Fin n × Nat) (e : clk r p.1+p.2<n) (z : Fin n) : (∃ i : Nat, i≤p.2 ∧ p.1+Fin.ofNat n i=z) ↔ clk r p.1≤clk r z ∧ clk r z≤clk r p.1+p.2 := by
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
theorem contact_clock (r : Fin n) (p q : Fin n × Nat) (e : clk r p.1+p.2<n) (f : clk r q.1+q.2<n) (h : clk r p.1+p.2≤clk r q.1+q.2) : meetsPool p q ↔ clk r q.1 ≤ clk r p.1+p.2 := by
  constructor
  · rintro ⟨i,j,u,v,g⟩
    have m := congrArg (clk r) g
    rw [clk_step,clk_step,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at m
    omega
  · intro u
    obtain ⟨j,v,b⟩ := (closed_clock r q f (p.1+Fin.ofNat n p.2)).mpr
      (by rw [clk_step,Nat.mod_eq_of_lt e]; exact ⟨u,h⟩)
    exact ⟨p.2,j,Nat.le_refl _,v,b.symm⟩
theorem cut_cost (r : Fin n) (w : Walks n) (e : ∀ p ∈ w, clk r p.1+p.2<n) : ((w.map Prod.fst).map (clk r)).sum + span w = ((ends w).map (clk r)).sum := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    have z := ih (fun x h => e x (by simp [h]))
    simp only [ends,span,List.map_cons,List.sum_cons] at *
    rw [clk_step,Nat.mod_eq_of_lt (e p (by simp))]
    omega
theorem perm_liftD {α β : Type} (f : α → β) (xs : List α) (ys : List β) (p : (xs.map f).Perm ys) : ∃ us : List α, us.Perm xs ∧ us.map f=ys := by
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
theorem greedy_allowed (a : Times) (xs ts : List Nat) (p : choosesFirst a xs ts) : allowedD a xs ts := by
  induction ts generalizing xs with
  | nil => cases xs <;> first | trivial | contradiction
  | cons t ts ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [choosesFirst] at p
      exact ⟨p.1,ih _ p.2.2⟩
theorem greedy_unique (a : Times) (xs ys ts : List Nat) (p : choosesFirst a xs ts) (q : choosesFirst a ys ts) (e : xs.Perm ys) : xs=ys := by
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
theorem greedy_exists (a : Times) (xs ts : List Nat) (sz : xs.length=ts.length) (o : orderedD ts) (p : prefixOK a xs 0 ts) : ∃ ys ∈ schedules a xs ts, choosesFirst a ys ts := by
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
theorem add_natD (x : Fin n) (a b : Nat) : x+Fin.ofNat n (a+b) = x+Fin.ofNat n a+Fin.ofNat n b := by
  rw [assoc]
  exact congrArg (fun u => x+u) (Fin.ext (Nat.add_mod _ _ _))
theorem offset_iff (x y : Fin n) (a b : Nat) (h : a+b<n) : meetsPool (x,a) (y,b) ↔ clk x (y+Fin.ofNat n b) ≤ a+b := by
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
theorem contact_translations (x y : Fin n) (a b : Nat) (h : a+b<n) : S (fun t => offsetYes x (y+t) a b) = ((a+b+1:Nat):Int) := by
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
theorem exchange_unique (x y : Fin n) (a b : Nat) (s : a+b<n) (m : meetsPool (x,a) (y,b)) : ∃ u v, flipD x y a b u v ∧ flipD x y u v a b ∧ ∀ i j, flipD x y a b i j → i=u ∧ j=v := by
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
theorem counted_interval (r : Fin n) (p q : Fin n × Nat) (e : clk r p.1+p.2<n) (f : clk r q.1+q.2<n) (h : clk r p.1+p.2≤clk r q.1+q.2) : meetsPool p q ↔ ∃ i, i≤q.2 ∧ q.1+Fin.ofNat n i=p.1+Fin.ofNat n p.2 ∧ (i<q.2 ∨ (i=q.2 ∧ clk r p.1+p.2=clk r q.1+q.2)) := by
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
theorem count_all_contacts (a : Times) (xs ts ys : List Nat) (o : orderedD ts) (sz : xs.length=ts.length) (m : ys ∈ schedules a xs ts) : 2*((schedules a xs ts).length-1) ≤ (schedules a xs ts).length * contactsD a ys ts ∧ (2*((schedules a xs ts).length-1) = (schedules a xs ts).length * contactsD a ys ts ↔ contactsD a ys ts ≤ 1) := by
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
theorem pair_in_list (p q : Fin n × Nat) (w : Walks n) (h : p.2+q.2<n) : q ∈ meetList p w ↔ q ∈ w ∧ meetsPool p q := by
  obtain ⟨x,a⟩ := p
  obtain ⟨y,b⟩ := q
  change a+b<n at h
  simp [meetList,offsetYes,offset_iff x y a b h]
theorem counted_list (p : Fin n × Nat) (w : Walks n) (r : Fin n) (a : clk r p.1+p.2<n) (b : ∀ q ∈ w, clk r q.1+q.2<n) (h : ∀ q ∈ w, clk r p.1+p.2≤clk r q.1+q.2) (m : ∀ q ∈ w, p.2+q.2<n) : (meetList p w).length = (w.filter (fun q => decide (clk r q.1 ≤ clk r p.1+p.2))).length := by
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
theorem contact_index (r : Fin n) (A : Nat → Fin n) (ys : List Nat) (w : Walks n) (s : span w<n) (e : w.map Prod.fst=ys.map A) (a : ∀ p ∈ w, clk r p.1+p.2<n) (h : orderedD ((ends w).map (clk r))) : totalMeet w = contactsD (clk r ∘ A) ys ((ends w).map (clk r)) := by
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
variable {V : Type} {n : Nat}
def wtPth (b : Nat → Nat) (l : Block) := (l.map b).sum
theorem appendPth (b : Nat → Nat) (u v : Block) : wtPth b (u++v) = wtPth b u + wtPth b v := by simp [wtPth]
theorem positivePth (b : Nat → Nat) (pos : ∀ i, 0 < b i) (l : Block) (ne : l ≠ []) : 0 < wtPth b l := by
  cases l with
  | nil => contradiction
  | cons a l => exact Nat.lt_of_lt_of_le (pos a) (Nat.le_add_right _ _)
def noTriplePth (b : Nat → Nat) (n : Nat) (l : Block) :=
  ∀ u v w : Block, l.Perm (u++v++w) →
    wtPth b u = n → wtPth b v = n → wtPth b w = n → False
theorem pathGainPth [NeZero n] (t h : Nat → V) (b : Nat → Nat) (f : V → Fin n) (q : respects t h (fun i => Fin.ofNat n (b i)) f) (x y : V) (l : Block) (w : traceWalk t h x l y) : f y = f x + Fin.ofNat n (wtPth b l) := by
  rw [propagate _ _ _ _ q _ _ _ w]
  congr 1
  induction l generalizing x with
  | nil => simp [wtPth,gainSum]
  | cons a l ih =>
    rw [traceWalk] at w
    rw [gainSum,ih _ w.2]
    exact Fin.ext (Nat.add_mod _ _ _).symm
theorem closedPth [NeZero n] (t h : Nat → V) (b : Nat → Nat) (f : V → Fin n) (q : respects t h (fun i => Fin.ofNat n (b i)) f) (pos : ∀ i, 0 < b i) (x : V) (l : Block) (ne : l ≠ []) (w : traceWalk t h x l x) : n ≤ wtPth b l := by
  apply cycle_lower b l pos ne (n:=n)
  have e := propagate _ _ _ _ q _ _ _ w
  rw [comm] at e
  exact ((move _ _ _).mp e.symm).trans (ai _)
theorem threePth [NeZero n] (t h : Nat → V) (b : Nat → Nat) (f : V → Fin n) (q : respects t h (fun i => Fin.ofNat n (b i)) f) (pos : ∀ i, 0 < b i) (l : Block) (mass : wtPth b l = 3*n) (no : noTriplePth b n l) (x y z : V) (u v w : Block) (p : l.Perm (u++v++w)) (a : u ≠ []) (c : v ≠ []) (d : w ≠ []) (r : traceWalk t h x u x) (s : traceWalk t h y v y) (o : traceWalk t h z w z) : False := by
  have e := closedPth _ _ _ _ q pos _ _ a r
  have g := closedPth _ _ _ _ q pos _ _ c s
  have j := closedPth _ _ _ _ q pos _ _ d o
  have k : wtPth b l = wtPth b (u++v++w) := time_weight _ _ _ p
  rw [appendPth,appendPth] at k
  exact no _ _ _ p (by omega) (by omega) (by omega)
theorem oppositePth [NeZero n] (t h : Nat → V) (b : Nat → Nat) (f : V → Fin n) (q : respects t h (fun i => Fin.ofNat n (b i)) f) (pos : ∀ i, 0 < b i) (l : Block) (mass : wtPth b l = 3*n) (no : noTriplePth b n l) (x y z : V) (a c d u v w : Block) (p : l.Perm ((a++c++d)++(u++v++w))) (aa : a ≠ []) (cc : c ≠ []) (dd : d ≠ []) (r : traceWalk t h x a y) (s : traceWalk t h y c z) (o : traceWalk t h z d x) (rr : traceWalk t h x u z) (ss : traceWalk t h z v y) (oo : traceWalk t h y w x) : False := by
  apply threePth t h b f q pos l mass no x y z (a++w) (c++v) (d++u)
  · apply p.trans
    apply List.perm_iff_count.mpr
    intro i
    simp only [List.count_append]
    omega
  · simp [aa]
  · simp [cc]
  · simp [dd]
  · exact (trace_join _ _ _ _ _ _).mpr ⟨y,r,oo⟩
  · exact (trace_join _ _ _ _ _ _).mpr ⟨z,s,ss⟩
  · exact (trace_join _ _ _ _ _ _).mpr ⟨x,o,rr⟩
def beforePth (x y : V) (l : List V) :=
  ∃ u v w : List V, l = u ++ x :: (v ++ y :: w)
theorem inversionPth (u v : List V) (a : u.Nodup) (c : v.Nodup) (same : ∀ x, x ∈ u ↔ x ∈ v) (ne : u ≠ v) : ∃ x y, beforePth x y u ∧ beforePth y x v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => contradiction
    | cons y ys => have := same y; simp at this
  | cons x xs ih =>
    cases v with
    | nil => have := same x; simp at this
    | cons y ys =>
      by_cases eq : x=y
      · subst y
        obtain ⟨d,e⟩ := List.nodup_cons.mp a
        obtain ⟨g,k⟩ := List.nodup_cons.mp c
        have m (z) : z ∈ xs ↔ z ∈ ys := by
          by_cases r : z=x
          · simp [r,d,g]
          · simpa [r] using same z
        obtain ⟨i,j,⟨a₁,a₂,a₃,h₁⟩,⟨b₁,b₂,b₃,h₂⟩⟩ :=
          ih ys e k m (fun h => ne (by rw [h]))
        exact ⟨i,j,⟨x::a₁,a₂,a₃,by simp [h₁]⟩,⟨x::b₁,b₂,b₃,by simp [h₂]⟩⟩
      · have hy : y ∈ xs := by simpa [Ne.symm eq] using (same y).mpr (by simp)
        have hx : x ∈ ys := by simpa [eq] using (same x).mp (by simp)
        obtain ⟨v,w,hv⟩ := List.append_of_mem hy
        obtain ⟨r,s,hr⟩ := List.append_of_mem hx
        exact ⟨x,y,⟨[],v,w,by simp [hv]⟩,⟨[],r,s,by simp [hr]⟩⟩
def marksPth (t : Nat → V) (p : V → Bool) (l : Block) := (l.map t).filter p
theorem liftMarkPth (t : Nat → V) (p : V → Bool) (l : Block) (u v : List V) (x : V) (e : marksPth t p l = u++x::v) : ∃ a i w, l = a++i::w ∧ t i=x ∧ marksPth t p a=u ∧ marksPth t p w=v := by
  induction l generalizing u with
  | nil => simp [marksPth] at e
  | cons j l ih =>
    by_cases q : p (t j) = true
    · have m : marksPth t p (j::l) = t j :: marksPth t p l := by simp [marksPth,q]
      rw [m] at e
      cases u with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at e
        exact ⟨[],j,l,rfl,e.1,rfl,e.2⟩
      | cons y ys =>
        simp only [List.cons_append,List.cons.injEq] at e
        obtain ⟨a,i,w,g,h,k,d⟩ := ih ys e.2
        exact ⟨j::a,i,w,by simp [g],h,by simpa [marksPth,q,← e.1] using k,d⟩
    · have m : marksPth t p (j::l) = marksPth t p l := by simp [marksPth,q]
      rw [m] at e
      obtain ⟨a,i,w,g,h,k,d⟩ := ih u e
      exact ⟨j::a,i,w,by simp [g],h,by simpa [marksPth,q] using k,d⟩
theorem splitBeforePth (t h : Nat → V) (p : V → Bool) (x y z : V) (i : Nat) (l : Block) (q : traceWalk t h x (i::l) x) (r : beforePth y z (marksPth t p l)) : ∃ a c d : Block, i::l = a++c++d ∧ a ≠ [] ∧ c ≠ [] ∧ d ≠ [] ∧ traceWalk t h x a y ∧ traceWalk t h y c z ∧ traceWalk t h z d x := by
  obtain ⟨u,v,w,e⟩ := r
  obtain ⟨a,j,l₁,g,r₁,_,s⟩ := liftMarkPth _ _ _ _ _ _ e
  obtain ⟨c,k,d,m,r₂,_,_⟩ := liftMarkPth _ _ _ _ _ _ s
  subst l l₁
  obtain ⟨y',q₁,q'⟩ := (trace_join t h x x (i::a) _).mp q
  obtain ⟨z',q₂,q₃⟩ := (trace_join t h y' x (j::c) _).mp q'
  have ey : y'=y := (show y'=t j from (show y'=t j ∧ _ from q₂).1).trans r₁
  have ez : z'=z := (show z'=t k from (show z'=t k ∧ _ from q₃).1).trans r₂
  subst y' z'
  exact ⟨i::a,j::c,k::d,by simp,by simp,by simp,by simp,q₁,q₂,q₃⟩
def commonPth [DecidableEq V] (t : Nat → V) (u v : Block) (x : V) :=
  decide (x ∈ u.map t ∧ x ∈ v.map t)
theorem commonOrderPth [DecidableEq V] [NeZero n] (t h : Nat → V) (b : Nat → Nat) (f : V → Fin n) (q : respects t h (fun i => Fin.ofNat n (b i)) f) (pos : ∀ i, 0 < b i) (l : Block) (mass : wtPth b l = 3*n) (no : noTriplePth b n l) (x : V) (u v : Block) (perm : l.Perm (u++v)) (a : u ≠ []) (c : v ≠ []) (du : (u.map t).Nodup) (dv : (v.map t).Nodup) (r : traceWalk t h x u x) (s : traceWalk t h x v x) : marksPth t (commonPth t u v) u = marksPth t (commonPth t u v) v := by
  cases u with
  | nil => contradiction
  | cons i u =>
    cases v with
    | nil => contradiction
    | cons j v =>
      let p := commonPth t (i::u) (j::v)
      have e : t i=x := (show x=t i ∧ _ from r).1.symm
      have g : t j=x := (show x=t j ∧ _ from s).1.symm
      have hp : p x = true := by simp [p,commonPth,e,g]
      have uu := List.nodup_cons.mp (show (x::u.map t).Nodup by simpa [e] using du)
      have vv := List.nodup_cons.mp (show (x::v.map t).Nodup by simpa [g] using dv)
      have same (z : V) : z ∈ marksPth t p u ↔ z ∈ marksPth t p v := by
        by_cases eq : z=x
        · simp [marksPth,eq,uu.1,vv.1]
        · simp only [marksPth,List.mem_filter,p,commonPth,List.map_cons,e,g,List.mem_cons,
            decide_eq_true_eq]
          grind
      change marksPth t p (i::u) = marksPth t p (j::v)
      have r' : marksPth t p u = marksPth t p v := by
        apply Classical.byContradiction
        intro ne
        obtain ⟨y,z,m,k⟩ := inversionPth _ _ (uu.2.sublist (List.filter_sublist))
          (vv.2.sublist (List.filter_sublist)) same ne
        obtain ⟨a₁,a₂,a₃,ea,n₁,n₂,n₃,r₁,r₂,r₃⟩ := splitBeforePth _ _ _ _ _ _ _ _ r m
        obtain ⟨b₁,b₂,b₃,eb,_,_,_,s₁,s₂,s₃⟩ := splitBeforePth _ _ _ _ _ _ _ _ s k
        rw [ea,eb] at perm
        exact oppositePth _ _ _ _ q pos _ mass no _ _ _ _ _ _ _ _ _ perm
          n₁ n₂ n₃ r₁ r₂ r₃ s₁ s₂ s₃
      simpa [marksPth,e,g,hp] using r'
theorem peelPth (t : Nat → V) (p : V → Bool) (l : Block) : ∃ a v : Block, l = a++v ∧ marksPth t p a=[] ∧ (v=[] ∨ ∃ j w, v=j::w ∧ p (t j)=true) := by
  induction l with
  | nil => exact ⟨[],[],rfl,rfl,Or.inl rfl⟩
  | cons j l ih =>
    by_cases e : p (t j)=true
    · exact ⟨[],_,rfl,rfl,Or.inr ⟨j,l,rfl,e⟩⟩
    obtain ⟨a,v,g,k,d⟩ := ih
    exact ⟨j::a,v,by simp [g],by simpa [marksPth,e] using k,d⟩
def freshPth (t : Nat → V) (p : V → Bool) (l : Block) :=
  l=[] ∨ ∃ i a, l=i::a ∧ p (t i)=true
def legPth (t h : Nat → V) (p : V → Bool) (x y : V) (a : Block) :=
  a ≠ [] ∧ traceWalk t h x a y ∧ p x=true ∧ marksPth t p a.tail=[]
theorem stepPth (t h : Nat → V) (p : V → Bool) (x y : V) (l : Block) (tr : traceWalk t h x l y) (r : freshPth t p l) (z : V) (zs : List V) (e : marksPth t p l=z::zs) : ∃ a v, l=a++v ∧ legPth t h p x (zs.headD y) a ∧ traceWalk t h (zs.headD y) v y ∧ freshPth t p v ∧ marksPth t p v=zs := by
  rcases r with rfl|⟨i,l,rfl,m⟩
  · simp [marksPth] at e
  obtain ⟨a,v,g,k,d⟩ := peelPth t p l
  have ex : x=t i := (show x=t i ∧ _ from tr).1
  subst l
  obtain ⟨w,qa,qv⟩ := (trace_join t h x y (i::a) v).mp tr
  have ev : marksPth t p v=zs := by
    unfold marksPth at k e ⊢
    simp [m,k] at e
    exact e.2
  have ew : zs.headD y=w := by
    rw [← ev]
    rcases d with rfl|⟨j,l',rfl,dj⟩
    · exact (show w=y from qv).symm
    · have ee : w=t j := (show w=t j ∧ _ from qv).1
      simp [marksPth,dj,ee]
  rw [ew]
  exact ⟨i::a,v,rfl,⟨by simp,qa,ex.symm ▸ m,k⟩,qv,d,ev⟩
abbrev PairPth := Block × Block
abbrev PairsPth := List PairPth
def chainPth (t h : Nat → V) (p : V → Bool) (y : V) :
    V → PairsPth → Prop
  | x, [] => x=y
  | x, (a,c)::ps => ∃ z, legPth t h p x z a ∧ legPth t h p x z c ∧ chainPth t h p y z ps
def leftPth (ps : PairsPth) := ps.flatMap Prod.fst
def rightPth (ps : PairsPth) := ps.flatMap Prod.snd
theorem segmentPth (t h : Nat → V) (p : V → Bool) (x y : V) (u v : Block) (r : traceWalk t h x u y) (s : traceWalk t h x v y) (fu : freshPth t p u) (fv : freshPth t p v) (zs : List V) (eu : marksPth t p u=zs) (ev : marksPth t p v=zs) : ∃ ps, leftPth ps=u ∧ rightPth ps=v ∧ chainPth t h p y x ps ∧ ps.length=zs.length := by
  induction zs generalizing x u v with
  | nil =>
    have aux (l) (g : freshPth t p l) (k : marksPth t p l=[]) : l=[] := by
      rcases g with e|⟨i,a,rfl,m⟩
      · exact e
      simp [marksPth,m] at k
    have e := aux _ fu eu
    have g := aux _ fv ev
    subst u v
    exact ⟨[],rfl,rfl,r,rfl⟩
  | cons z zs ih =>
    obtain ⟨a,u',g,a₁,a₂,a₃,a₄⟩ := stepPth _ _ _ _ _ _ r fu _ _ eu
    obtain ⟨c,v',k,c₁,c₂,c₃,c₄⟩ := stepPth _ _ _ _ _ _ s fv _ _ ev
    obtain ⟨ps,ea,ec,hp,sz⟩ := ih _ _ _ a₂ c₂ a₃ c₃ a₄ c₄
    exact ⟨(a,c)::ps,show a++leftPth ps=u by rw [ea,g],
      show c++rightPth ps=v by rw [ec,k],⟨_,a₁,c₁,hp⟩,by simp [sz]⟩
theorem nonemptyPth (t h : Nat → V) (p : V → Bool) (x y : V) (ps : PairsPth) (ch : chainPth t h p y x ps) (d : PairPth) (hd : d ∈ ps) : d.1 ≠ [] ∧ d.2 ≠ [] := by
  induction ps generalizing x with
  | nil => contradiction
  | cons r ps ih =>
    obtain ⟨z,a,c,e⟩ := ch
    rcases List.mem_cons.mp hd with rfl|m
    · exact ⟨a.1,c.1⟩
    exact ih _ e m
theorem congruentPth [NeZero n] (t h : Nat → V) (b : Nat → Nat) (f : V → Fin n) (q : respects t h (fun i => Fin.ofNat n (b i)) f) (p : V → Bool) (x y : V) (ps : PairsPth) (ch : chainPth t h p y x ps) (d : PairPth) (hd : d ∈ ps) : wtPth b d.1 % n = wtPth b d.2 % n := by
  induction ps generalizing x with
  | nil => contradiction
  | cons r ps ih =>
    obtain ⟨z,a,c,e⟩ := ch
    rcases List.mem_cons.mp hd with rfl|m
    · have u := pathGainPth _ _ _ _ q _ _ _ a.2.1
      have v := pathGainPth _ _ _ _ q _ _ _ c.2.1
      rw [comm] at u v
      exact congrArg Fin.val (((move _ _ _).mp u.symm).trans ((move _ _ _).mp v.symm).symm)
    exact ih _ e m
theorem sizePth (ps : PairsPth) (ne : ∀ d ∈ ps, d.1 ≠ [] ∧ d.2 ≠ []) : 2*ps.length ≤ (leftPth ps ++ rightPth ps).length := by
  induction ps with
  | nil => simp
  | cons d ps ih =>
    have u := List.length_pos_iff.mpr (ne d (by simp)).1
    have v := List.length_pos_iff.mpr (ne d (by simp)).2
    have k := ih (fun a g => ne a (by simp [g]))
    simp only [List.length_append,leftPth,rightPth,List.flatMap_cons,List.length_cons] at k ⊢
    omega
theorem gapPth {a c : Nat} (ha : a≤n) (hc : 0<c) (e : a%n=c%n) : a=c ∨ a+n≤c := by
  by_cases u : c<n
  · rw [Nat.mod_eq_of_lt u] at e
    rcases Nat.eq_or_lt_of_le ha with rfl|r
    · rw [Nat.mod_self] at e; omega
    rw [Nat.mod_eq_of_lt r] at e
    exact Or.inl e
  have h : n≤c := by omega
  by_cases r : a<n
  · rw [Nat.mod_eq_of_lt r,Nat.mod_eq_sub_mod h] at e
    have k := Nat.mod_le (c-n) n
    omega
  have en : a=n := by omega
  rw [en,Nat.mod_self,Nat.mod_eq_sub_mod h] at e
  by_cases l : c-n<n
  · rw [Nat.mod_eq_of_lt l] at e
    omega
  omega
def bluePth (b : Nat → Nat) (ps : PairsPth) :=
  ∀ d ∈ ps, wtPth b d.1=wtPth b d.2
def redPth (b : Nat → Nat) (n : Nat) (ps : PairsPth) :=
  ∃ u d v, ps=u++d::v ∧ bluePth b (u++v) ∧ wtPth b d.2=wtPth b d.1+n
theorem classifyPth (b : Nat → Nat) (ps : PairsPth) (pos : ∀ d ∈ ps, 0<wtPth b d.2) (con : ∀ d ∈ ps, wtPth b d.1%n=wtPth b d.2%n) (lo : wtPth b (leftPth ps)≤n) (hn : 0<n) : wtPth b (leftPth ps)≤wtPth b (rightPth ps) ∧ (wtPth b (leftPth ps)=wtPth b (rightPth ps) → bluePth b ps) ∧ (wtPth b (leftPth ps)+n=wtPth b (rightPth ps) → redPth b n ps) := by
  induction ps with
  | nil =>
    simp [leftPth,rightPth,bluePth,Nat.ne_of_gt hn]
  | cons d ps ih =>
    change wtPth b (d.1++leftPth ps)≤n at lo
    rw [appendPth] at lo
    have e := gapPth (a:=wtPth b d.1) (by omega) (pos d (by simp)) (con d (by simp))
    obtain ⟨k,g,m⟩ := ih (fun i h => pos _ (by simp [h])) (fun i h => con _ (by simp [h]))
      (by omega)
    have u : wtPth b (leftPth (d::ps)) = wtPth b d.1 + wtPth b (leftPth ps) :=
      appendPth _ _ _
    have v : wtPth b (rightPth (d::ps)) = wtPth b d.2 + wtPth b (rightPth ps) :=
      appendPth _ _ _
    rw [u,v]
    refine ⟨by omega,?_,?_⟩
    · intro eq i hi
      rcases List.mem_cons.mp hi with rfl|r
      · omega
      exact g (by omega) i r
    · intro eq
      rcases e with r|r
      · obtain ⟨a,j,c,w,y,z⟩ := m (by omega)
        refine ⟨d::a,j,c,by simp [w],?_,z⟩
        intro i hi
        rcases List.mem_cons.mp hi with rfl|h
        · exact r
        exact y i h
      · exact ⟨[],d,ps,rfl,g (by omega),by omega⟩
theorem pairedPathsPth [DecidableEq V] [NeZero n] (t h : Nat → V) (b : Nat → Nat) (f : V → Fin n) (q : respects t h (fun i => Fin.ofNat n (b i)) f) (pos : ∀ i, 0 < b i) (l : Block) (no : noTriplePth b n l) (x : V) (u v : Block) (perm : l.Perm (u++v)) (au : wtPth b u=n) (av : wtPth b v=2*n) (du : (u.map t).Nodup) (dv : (v.map t).Nodup) (r : traceWalk t h x u x) (s : traceWalk t h x v x) : ∃ ps, leftPth ps=u ∧ rightPth ps=v ∧ chainPth t h (commonPth t u v) x x ps ∧ ps.length=(marksPth t (commonPth t u v) u).length ∧ 2*ps.length≤l.length ∧ redPth b n ps := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have a : u≠[] := by intro e; rw [e,show wtPth b []=0 from rfl] at au; omega
  have c : v≠[] := by intro e; rw [e,show wtPth b []=0 from rfl] at av; omega
  have mass : wtPth b l=3*n := by
    rw [show wtPth b l=wtPth b (u++v) from time_weight _ _ _ perm,appendPth]
    omega
  have order := commonOrderPth _ _ _ _ q pos _ mass no _ _ _ perm a c du dv r s
  let p := commonPth t u v
  have start (w : Block) (e : w≠[]) (g : traceWalk t h x w x) :
      ∃ i z, w=i::z ∧ t i=x := by
    cases w with
    | nil => contradiction
    | cons i w => exact ⟨i,w,rfl,(show x=t i ∧ _ from g).1.symm⟩
  obtain ⟨i,z,eu,ei⟩ := start u a r
  obtain ⟨j,w,ev,ej⟩ := start v c s
  have hp : p x=true := by simp [p,commonPth,eu,ev,ei,ej]
  obtain ⟨ps,e,g,ch,sz⟩ := segmentPth t h p x x u v r s
    (Or.inr ⟨i,z,eu,by rw [ei,hp]⟩) (Or.inr ⟨j,w,ev,by rw [ej,hp]⟩) _ rfl order.symm
  have ne := nonemptyPth _ _ _ _ _ _ ch
  have bnd := sizePth ps ne
  rw [e,g,← perm.length_eq] at bnd
  refine ⟨ps,e,g,ch,sz,bnd,?_⟩
  exact (classifyPth _ _ (fun d h => positivePth b pos _ (ne d h).2)
    (congruentPth _ _ _ _ q _ _ _ _ ch) (by rw [e,au]; exact Nat.le_refl _) hn).2.2
      (by rw [e,g,au,av]; omega)
theorem injectTailPth (t : Nat → V) (l : Block) (d : (l.map t).Nodup) (i j : Nat) (hi : i∈l) (hj : j∈l) (e : t i=t j) : i=j := by
  induction l with
  | nil => contradiction
  | cons k l ih =>
    obtain ⟨u,r⟩ := List.nodup_cons.mp d
    rcases List.mem_cons.mp hi with rfl|h <;> rcases List.mem_cons.mp hj with rfl|g
    · rfl
    · exact False.elim (u (List.mem_map.mpr ⟨_,g,e.symm⟩))
    · exact False.elim (u (List.mem_map.mpr ⟨_,h,e⟩))
    exact ih r h g
theorem interiorPth [DecidableEq V] (t : Nat → V) (u v : Block) (du : (u.map t).Nodup) (dv : (v.map t).Nodup) (i j : Nat) (hi : i∈u++v) (hj : j∈u++v) (e : t i=t j) (m : commonPth t u v (t i)≠true) : i=j := by
  rcases List.mem_append.mp hi with r|r <;> rcases List.mem_append.mp hj with s|s
  · exact injectTailPth t u du _ _ r s e
  · exact False.elim (m (decide_eq_true ⟨List.mem_map.mpr ⟨_,r,rfl⟩,
      List.mem_map.mpr ⟨_,s,e.symm⟩⟩))
  · exact False.elim (m (decide_eq_true ⟨List.mem_map.mpr ⟨_,s,e.symm⟩,
      List.mem_map.mpr ⟨_,r,rfl⟩⟩))
  exact injectTailPth t v dv _ _ r s e
theorem traceUniquePth (t h : Nat → V) (p : V → Bool) (l : Block) (uniq : ∀ i j, i∈l → j∈l → t i=t j → p (t i)≠true → i=j) (a c : Block) (x y z : V) (r : traceWalk t h x a y) (s : traceWalk t h x c z) (ea : marksPth t p a=[]) (ec : marksPth t p c=[]) (ha : a ⊆ l) (hc : c ⊆ l) (my : p y=true) (mz : p z=true) : a=c ∧ y=z := by
  induction a generalizing c x with
  | nil =>
    have g : x=y := r
    cases c with
    | nil => exact ⟨rfl,g.symm.trans (show x=z from s)⟩
    | cons j c =>
      have e : p (t j)=true := by rw [← (show x=t j ∧ _ from s).1,g,my]
      simp [marksPth,e] at ec
  | cons i a ih =>
    rw [traceWalk] at r
    have u : p (t i) ≠ true := by intro e; simp [marksPth,e] at ea
    cases c with
    | nil => exact False.elim (u (by rw [← r.1,show x=z from s,mz]))
    | cons j c =>
      rw [traceWalk] at s
      have e := uniq i j (ha (by simp)) (hc (by simp)) (r.1.symm.trans s.1) u
      subst j
      obtain ⟨g,k⟩ := ih c _ r.2 s.2 (by simpa [marksPth,u] using ea)
        (by simpa [marksPth,u] using ec) (fun _ h => ha (by simp [h]))
        (fun _ h => hc (by simp [h]))
      exact ⟨by rw [g],k⟩
theorem legUniquePth [DecidableEq V] (t h : Nat → V) (u v : Block) (du : (u.map t).Nodup) (dv : (v.map t).Nodup) (i : Nat) (a c : Block) (x y z : V) (r : legPth t h (commonPth t u v) x y (i::a)) (s : legPth t h (commonPth t u v) x z (i::c)) (ha : i::a ⊆ u++v) (hc : i::c ⊆ u++v) (my : commonPth t u v y=true) (mz : commonPth t u v z=true) : a=c ∧ y=z := by
  exact traceUniquePth _ _ _ _ (interiorPth t u v du dv) _ _ (h i) y z
    (show x=t i ∧ _ from r.2.1).2 (show x=t i ∧ _ from s.2.1).2 r.2.2.2 s.2.2.2
    (fun _ g => ha (by simp [g])) (fun _ g => hc (by simp [g])) my mz
variable {α β : Type}
theorem flatSizePth (xs : List α) (f : α → List β) (k : Nat) (q : ∀ i∈xs, (f i).length=k) : (xs.flatMap f).length=xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,q _ (by simp),ih (fun i h => q _ (by simp [h])),
      List.length_cons,Nat.succ_mul,Nat.add_comm]
theorem injMapPth (xs : List α) (f : α → β) (e : ∀ i j, f i=f j → i=j) (d : xs.Nodup) : (xs.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun {i j} h q => h (e i j q)) d
theorem flatUniquePth (xs : List α) (f : α → List β) (d : xs.Nodup) (r : ∀ x∈xs, (f x).Nodup) (u : ∀ i j z, z∈f i → z∈f j → i=j) : (xs.flatMap f).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨r,List.Pairwise.imp ?_ d⟩
  intro i j h a g b k e
  subst b
  exact h (u _ _ _ g k)
def ordersPth : Nat → Block → Blocks
  | 0, _ => [[]]
  | k+1, xs => xs.flatMap fun i => (ordersPth k (xs.erase i)).map (i :: ·)
theorem orderCountPth (k : Nat) (xs : Block) (sz : xs.length=k) : (ordersPth k xs).length=factorial k := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    rw [ordersPth,flatSizePth _ _ (factorial k),sz,factorial]
    intro i hi
    rw [List.length_map,ih _ (by rw [List.length_erase_of_mem hi,sz]; simp)]
theorem orderMemPth (k : Nat) (xs ys : Block) (sz : xs.length=k) : ys∈ordersPth k xs ↔ ys.Perm xs := by
  induction k generalizing xs ys with
  | zero =>
    have g := List.length_eq_zero_iff.mp sz
    subst xs
    simp [ordersPth]
  | succ k ih =>
    rw [ordersPth,List.mem_flatMap]
    constructor
    · rintro ⟨i,hi,g⟩
      obtain ⟨a,q,rfl⟩ := List.mem_map.mp g
      have r := (ih _ a (by rw [List.length_erase_of_mem hi,sz]; simp)).mp q
      exact (r.cons i).trans (List.perm_cons_erase hi).symm
    · intro q
      cases ys with
      | nil => have := q.length_eq; simp [sz] at this
      | cons i a =>
        have hi := q.mem_iff.mp (show i∈i::a by simp)
        refine ⟨i,hi,List.mem_map.mpr ⟨a,?_,rfl⟩⟩
        exact (ih _ a (by rw [List.length_erase_of_mem hi,sz]; simp)).mpr
          (q.trans (List.perm_cons_erase hi)).cons_inv
theorem orderUniquePth (k : Nat) (xs : Block) (d : xs.Nodup) : (ordersPth k xs).Nodup := by
  induction k generalizing xs with
  | zero => simp [ordersPth]
  | succ k ih =>
    rw [ordersPth]
    apply flatUniquePth _ _ d
    · intro i _
      exact injMapPth _ _ (by simp) (ih _ (d.erase i))
    · intro i j z r s
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp r
      obtain ⟨c,_,g⟩ := List.mem_map.mp s
      exact (List.cons.inj g).1.symm
def wordsPth : Blocks → List Blocks
  | [] => [[]]
  | a::xs => (ordersPth a.length a).flatMap fun v => (wordsPth xs).map (v :: ·)
def weightPth (xs : Blocks) := (xs.map fun v => factorial v.length).prod
theorem wordsCountPth (xs : Blocks) : (wordsPth xs).length=weightPth xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [wordsPth,flatSizePth _ _ (weightPth xs),orderCountPth _ _ rfl]
    · rfl
    intro v _
    rw [List.length_map,ih]
def sameBlocksPth : Blocks → Blocks → Prop
  | [], [] => True
  | v::ys, a::xs => v.Perm a ∧ sameBlocksPth ys xs
  | _, _ => False
theorem wordsMemPth (xs ys : Blocks) : ys∈wordsPth xs ↔ sameBlocksPth ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [wordsPth,sameBlocksPth]
  | cons a xs ih =>
    cases ys with
    | nil => simp [wordsPth,sameBlocksPth]
    | cons v ys =>
      simp [wordsPth,ih,orderMemPth,sameBlocksPth]
theorem wordsUniquePth (xs : Blocks) (d : ∀ a∈xs, a.Nodup) : (wordsPth xs).Nodup := by
  induction xs with
  | nil => simp [wordsPth]
  | cons a xs ih =>
    rw [wordsPth]
    apply flatUniquePth _ _ (orderUniquePth _ _ (d a (by simp)))
    · intro i _
      exact injMapPth _ _ (by simp) (ih (fun y h => d y (by simp [h])))
    · intro i j z r s
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp r
      obtain ⟨c,_,g⟩ := List.mem_map.mp s
      exact (List.cons.inj g).1.symm
def blocksPth (r : PairPth) (ps : PairsPth) := (r::ps).flatMap fun d => [d.1,d.2]
def codesPth (r : PairPth) (ps : PairsPth) :=
  (ordersPth ps.length (List.range ps.length)).flatMap fun v =>
    (wordsPth (blocksPth r ps)).map (v :: ·)
theorem codeCountPth (r : PairPth) (ps : PairsPth) : (codesPth r ps).length=factorial ps.length * weightPth (blocksPth r ps) := by
  rw [codesPth,flatSizePth _ _ (weightPth (blocksPth r ps)),orderCountPth _ _ (by simp)]
  intro i _
  rw [List.length_map,wordsCountPth]
theorem codeMemPth (r : PairPth) (ps : PairsPth) (v : Block) (w : Blocks) : v::w ∈ codesPth r ps ↔ v.Perm (List.range ps.length) ∧ sameBlocksPth w (blocksPth r ps) := by
  simp [codesPth,wordsMemPth,orderMemPth]
theorem codeUniquePth (r : PairPth) (ps : PairsPth) (d : (blocksPth r ps).flatten.Nodup) : (codesPth r ps).Nodup := by
  have e (a) (g : a∈blocksPth r ps) : a.Nodup := by
    obtain ⟨u,v,h⟩ := List.append_of_mem g
    rw [h,List.flatten_append,List.flatten_cons] at d
    exact (List.nodup_append.mp (List.nodup_append.mp d).2.1).1
  rw [codesPth]
  apply flatUniquePth _ _ (orderUniquePth _ _ List.nodup_range)
  · intro i _
    exact injMapPth _ _ (by simp) (wordsUniquePth _ e)
  · intro i j z u v
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp u
    obtain ⟨c,_,g⟩ := List.mem_map.mp v
    exact (List.cons.inj g).1.symm
theorem codeSignedPth (r : PairPth) (ps : PairsPth) : tot (codesPth r ps) (fun _ => (-1:Int)^(ps.length+1)) = (-1:Int)^(ps.length+1) * factorial ps.length * weightPth (blocksPth r ps) := by
  have k (ys : List Blocks) (c : Int) : tot ys (fun _ => c) = c * ys.length := by
    induction ys with
    | nil => simp
    | cons i ys ih => rw [tc,ih,List.length_cons,Int.natCast_add,Int.natCast_one,Int.mul_add,
        Int.mul_one,Int.add_comm]
  rw [k,codeCountPth,Int.natCast_mul,Int.mul_assoc]
theorem extPth (u v : Block) (du : u.Nodup) (dv : v.Nodup) (q : ∀ x, x∈u ↔ x∈v) : u.Perm v := by
  apply List.perm_iff_count.mpr
  intro i
  rw [du.count,dv.count]
  simp [q]
def insidePth (l a : Block) := l.filter fun i => decide (i∈a)
def outsidePth (l a : Block) := l.filter fun i => !decide (i∈a)
theorem splitPth (l a : Block) (dl : l.Nodup) (da : a.Nodup) (ha : a ⊆ l) : l.Perm (a++outsidePth l a) := by
  have g : (insidePth l a).Perm a := by
    apply extPth _ _ (dl.sublist List.filter_sublist) da
    intro x
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨ha h,h⟩⟩
  exact (List.filter_append_perm (fun i => decide (i∈a)) l).symm.trans
    (g.append_right _)
def validCrossPth (b : Nat → Nat) (n : Nat) (l r u v s : Block) :=
  l.Perm (r++u++v++s) ∧ r≠[] ∧ u≠[] ∧ v≠[] ∧ s≠[] ∧
  wtPth b u=wtPth b v ∧ wtPth b s=wtPth b r+n
theorem crossBlocksPth (l a c : Block) (dl : l.Nodup) (da : a.Nodup) (dc : c.Nodup) (ha : a ⊆ l) (hc : c ⊆ l) : l.Perm (insidePth a c ++ outsidePth a c ++ outsidePth c a ++ outsidePth l (a++c)) ∧ (insidePth a c ++ outsidePth a c).Perm a ∧ (insidePth a c ++ outsidePth c a).Perm c := by
  have q : (insidePth a c ++ outsidePth a c).Perm a := List.filter_append_perm _ _
  have eq : (insidePth a c).Perm (insidePth c a) := by
    apply extPth _ _ (da.sublist List.filter_sublist) (dc.sublist List.filter_sublist)
    intro i
    simp [and_comm]
  have p : (outsidePth l a).Perm (outsidePth c a ++ outsidePth l (a++c)) := by
    have g : (outsidePth c a) ⊆ outsidePth l a := by
      intro i hi
      simp [outsidePth] at hi ⊢
      exact ⟨hc hi.1,hi.2⟩
    have k := splitPth _ _ (show (outsidePth l a).Nodup from dl.sublist List.filter_sublist)
      (show (outsidePth c a).Nodup from dc.sublist List.filter_sublist) g
    have e : outsidePth (outsidePth l a) (outsidePth c a)=outsidePth l (a++c) := by
      unfold outsidePth
      rw [List.filter_filter]
      congr 1
      funext x
      by_cases x₁ : x∈a <;> by_cases x₂ : x∈c <;> simp [x₁,x₂]
    rw [e] at k
    exact k
  refine ⟨?_,q,(eq.append_right _).trans (List.filter_append_perm _ _)⟩
  rw [List.append_assoc _ (outsidePth c a)]
  exact (splitPth _ _ dl da ha).trans (q.symm.append p)
theorem crossingPth (b : Nat → Nat) (pos : ∀ i, 0<b i) (l : Block) (dl : l.Nodup) (mass : wtPth b l=3*n) (no : noTriplePth b n l) (a c : Block) (da : a.Nodup) (dc : c.Nodup) (ha : a ⊆ l) (hc : c ⊆ l) (wa : wtPth b a=n) (wc : wtPth b c=n) (ne : ¬a.Perm c) : validCrossPth b n l (insidePth a c) (outsidePth a c) (outsidePth c a) (outsidePth l (a++c)) := by
  obtain ⟨q,p,g⟩ := crossBlocksPth l a c dl da dc ha hc
  generalize insidePth a c=r at *
  generalize outsidePth a c=u at *
  generalize outsidePth c a=v at *
  generalize outsidePth l (a++c)=s at *
  have e : wtPth b (r++u)=wtPth b a := time_weight _ _ _ p
  have f : wtPth b (r++v)=wtPth b c := time_weight _ _ _ g
  have k : wtPth b (r++u++v++s)=wtPth b l := time_weight _ _ _ q.symm
  simp only [appendPth] at e f k
  have pu : u≠[] ∨ v≠[] := by
    by_cases m : u=[]
    · right; intro o
      subst u v
      exact ne (p.symm.trans g)
    exact Or.inl m
  have nz : 0<wtPth b u := by
    rcases pu with h|h
    · exact positivePth _ pos _ h
    have := positivePth _ pos _ h
    omega
  have zero : wtPth b []=0 := rfl
  refine ⟨q,?_,?_,?_,?_,by omega,by omega⟩
  · intro h
    subst r
    rw [List.nil_append] at q
    exact no _ _ _ q (by omega) (by omega) (by omega)
  · intro h; subst u; omega
  · intro h; subst v; omega
  · intro h; subst s; omega
theorem crossInversePth (b : Nat → Nat) (l r u v s : Block) (dl : l.Nodup) (mass : wtPth b l=3*n) (cross : validCrossPth b n l r u v s) : wtPth b (r++u)=n ∧ wtPth b (r++v)=n ∧ ¬(r++u).Perm (r++v) ∧ (insidePth (r++u) (r++v)).Perm r ∧ (outsidePth (r++u) (r++v)).Perm u ∧ (outsidePth (r++v) (r++u)).Perm v ∧ (outsidePth l ((r++u)++(r++v))).Perm s := by
  obtain ⟨q,_,nu,_,_,e,g⟩ := cross
  have k : wtPth b (r++u++v++s)=wtPth b l := time_weight _ _ _ q.symm
  simp only [appendPth] at k ⊢
  obtain ⟨d,ds,hs⟩ := List.nodup_append.mp (dl.perm q)
  obtain ⟨d',dv,hv⟩ := List.nodup_append.mp d
  obtain ⟨dr,du,hu⟩ := List.nodup_append.mp d'
  have ru (i) (a : i∈r) (c : i∈u) := hu i a i c rfl
  have rv (i) (a : i∈r) (c : i∈v) := hv i (by simp [a]) i c rfl
  have uv (i) (a : i∈u) (c : i∈v) := hv i (by simp [a]) i c rfl
  have rs (i) (a : i∈r) (c : i∈s) := hs i (by simp [a]) i c rfl
  have us (i) (a : i∈u) (c : i∈s) := hs i (by simp [a]) i c rfl
  have vs (i) (a : i∈v) (c : i∈s) := hs i (by simp [a]) i c rfl
  have d'' : (r++v).Nodup := List.nodup_append.mpr ⟨dr,dv,by
    intro i a j c h
    subst j
    exact rv i a c⟩
  refine ⟨by omega,by omega,?_,?_,?_,?_,?_⟩
  · intro p
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil u nu
    rcases List.mem_append.mp (p.mem_iff.mp (show i ∈ r++u by simp [hi])) with h|h
    · exact ru _ h hi
    exact uv _ hi h
  · apply extPth _ _ (d'.sublist List.filter_sublist) dr
    intro i
    simp only [List.mem_filter,decide_eq_true_eq,List.mem_append]
    grind
  · apply extPth _ _ (d'.sublist List.filter_sublist) du
    intro i
    simp
    grind
  · apply extPth _ _ (d''.sublist List.filter_sublist) dv
    intro i
    simp
    grind
  · apply extPth _ _ (dl.sublist List.filter_sublist) ds
    intro i
    simp [q.mem_iff]
    grind
theorem crossTermPth (l a c : Block) : tot (codesPth (insidePth a c, outsidePth l (a++c)) [(outsidePth a c, outsidePth c a)]) (fun _ => (-1:Int)^2) = (factorial (insidePth a c).length : Int) * factorial (outsidePth a c).length * factorial (outsidePth c a).length * factorial (outsidePth l (a++c)).length := by
  refine (codeSignedPth (insidePth a c, outsidePth l (a++c)) [(outsidePth a c, outsidePth c a)]).trans ?_
  simp [weightPth,blocksPth,factorial]
  ac_rfl
def bothPth : PairsPth → Block
  | [] => []
  | (u,v)::ps => u++(v++bothPth ps)
theorem blueMassPth (b : Nat → Nat) (ps : PairsPth) (eq : bluePth b ps) : wtPth b (bothPth ps)=2*wtPth b (leftPth ps) := by
  induction ps with
  | nil => rfl
  | cons d ps ih =>
    have e := eq d (by simp)
    change wtPth b (d.1++(d.2++bothPth ps))=2*wtPth b (d.1++leftPth ps)
    rw [appendPth,appendPth,appendPth,ih (fun i h => eq _ (by simp [h]))]
    omega
theorem branchBoundPth (b : Nat → Nat) (n : Nat) (r : Block) (ps : PairsPth) (d : (r++bothPth ps).Nodup) (eq : bluePth b ps) (ne : ∀ a∈ps, a.1≠[]) (mass : wtPth b r + wtPth b (leftPth ps)=n) (F : Blocks) (all : ∀ a : Block, a.Nodup → r ⊆ a → a ⊆ r++bothPth ps → wtPth b a=n → ∃ c ∈ F, a.Perm c) : 2^ps.length ≤ F.length := by
  induction ps generalizing r F with
  | nil =>
    simp [bothPth] at d
    have e : wtPth b r=n := by simpa [leftPth,wtPth] using mass
    obtain ⟨c,hc,_⟩ := all r d (fun _ h => h) (by simp [bothPth]) e
    have := List.length_pos_of_mem hc
    simp; omega
  | cons a ps ih =>
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ (ne a (by simp))
    let p (l : Block) := decide (i∈l)
    have sz := (List.filter_append_perm p F).length_eq
    rw [List.length_append] at sz
    have eq' : bluePth b ps := fun z h => eq _ (by simp [h])
    have ne' : ∀ z∈ps, z.1≠[] := fun z h => ne _ (by simp [h])
    have e := eq a (by simp)
    change wtPth b r+wtPth b (a.1++leftPth ps)=n at mass
    rw [appendPth] at mass
    have u : ((r++a.1)++bothPth ps).Sublist (r++bothPth (a::ps)) := by
      rw [List.append_assoc]
      exact ((List.sublist_append_right a.2 (bothPth ps)).append_left a.1).append_left r
    have v : ((r++a.2)++bothPth ps).Sublist (r++bothPth (a::ps)) := by
      rw [List.append_assoc]
      exact (List.sublist_append_right a.1 (a.2++bothPth ps)).append_left r
    have no : i ∉ (r++a.2)++bothPth ps := by
      change (r++(a.1++(a.2++bothPth ps))).Nodup at d
      obtain ⟨_,d₁,h₁⟩ := List.nodup_append.mp d
      have h₂ := (List.nodup_append.mp d₁).2.2
      rw [List.append_assoc]
      intro h
      rcases List.mem_append.mp h with g|g
      · exact h₁ i g i (by simp [hi]) rfl
      exact h₂ i hi i g rfl
    have a₁ : 2^ps.length ≤ (F.filter p).length := by
      apply ih _ (d.sublist u) eq' ne' (by rw [appendPth]; omega)
      intro z dz rz hz wz
      obtain ⟨c,hc,q⟩ := all z dz (fun _ h => rz (by simp [h])) (hz.trans u.subset) wz
      exact ⟨c,List.mem_filter.mpr ⟨hc,decide_eq_true (q.mem_iff.mp (rz (by simp [hi])))⟩,q⟩
    have a₂ : 2^ps.length ≤ (F.filter fun z => !p z).length := by
      apply ih _ (d.sublist v) eq' ne' (by rw [appendPth]; omega)
      intro z dz rz hz wz
      obtain ⟨c,hc,q⟩ := all z dz (fun _ h => rz (by simp [h])) (hz.trans v.subset) wz
      have y : i∉c := fun g => no (hz (q.mem_iff.mpr g))
      exact ⟨c,List.mem_filter.mpr ⟨hc,by simp [p,y]⟩,q⟩
    rw [List.length_cons,Nat.pow_succ]
    omega
theorem orderBoundPth (b : Nat → Nat) (l r s : Block) (ps : PairsPth) (dl : l.Nodup) (mass : wtPth b l=3*n) (q : l.Perm (s++(r++bothPth ps))) (red : wtPth b s=wtPth b r+n) (blue : bluePth b ps) (ne : ∀ a∈ps, a.1≠[]) (F : Blocks) (all : ∀ a : Block, a.Nodup → a ⊆ l → wtPth b a=n → ∃ c∈F, a.Perm c) : 2^ps.length ≤ F.length := by
  have e : wtPth b (s++(r++bothPth ps))=wtPth b l := time_weight _ _ _ q.symm
  rw [appendPth,appendPth,blueMassPth _ _ blue] at e
  apply branchBoundPth b n r ps (List.nodup_append.mp (dl.perm q)).2.1 blue ne (by omega)
  intro a da _ ha wa
  exact all a da (fun x h => q.mem_iff.mpr (List.mem_append.mpr (Or.inr (ha h)))) wa
abbrev SitePth (n : Nat) := Fin n × Nat
def sameOnPth (l : Block) (t h u v : Nat → V) :=
  ∀ i∈l, u i=t i ∧ v i=h i
theorem keepTracePth (l : Block) (t h u v : Nat → V) (x y : V) (q : traceWalk t h x l y) (same : sameOnPth l t h u v) : traceWalk u v x l y := by
  induction l generalizing x with
  | nil => exact q
  | cons i l ih =>
    obtain ⟨a,c⟩ := same i (by simp)
    rw [traceWalk] at q ⊢
    rw [a,c]
    exact ⟨q.1,ih _ q.2 (fun j h => same _ (by simp [h]))⟩
theorem drawLegPth [NeZero n] (b : Nat → Nat) (l : Block) (dl : l.Nodup) (ne : l≠[]) (x y : SitePth n) (e : y.1=x.1+Fin.ofNat n (wtPth b l)) (t h : Nat → SitePth n) (q : respects t h (fun i => Fin.ofNat n (b i)) Prod.fst) : ∃ u v : Nat → SitePth n, respects u v (fun i => Fin.ofNat n (b i)) Prod.fst ∧ (∀ i, i∉l → u i=t i ∧ v i=h i) ∧ traceWalk u v x l y ∧ ∀ i∈l.tail, (u i).2=i := by
  induction l generalizing x with
  | nil => contradiction
  | cons i l ih =>
    obtain ⟨no,d⟩ := List.nodup_cons.mp dl
    have aux : ∃ u v : Nat → SitePth n, ∃ z : SitePth n,
        respects u v (fun i => Fin.ofNat n (b i)) Prod.fst ∧
        (∀ j, j∉l → u j=t j ∧ v j=h j) ∧ traceWalk u v z l y ∧
        (∀ j∈l, (u j).2=j) ∧ z.1=x.1+Fin.ofNat n (b i) := by
      cases l with
      | nil =>
        exact ⟨t,h,y,q,fun _ _ => ⟨rfl,rfl⟩,rfl,by simp,by simpa [wtPth] using e⟩
      | cons j l =>
        let z : SitePth n := (x.1+Fin.ofNat n (b i),j)
        have ez : y.1=z.1+Fin.ofNat n (wtPth b (j::l)) := by
          rw [e]
          unfold z
          dsimp only
          rw [assoc]
          congr 1
          exact Fin.ext (Nat.add_mod _ _ _)
        obtain ⟨u,v,r,s,w,k⟩ := ih d (by simp) z ez
        refine ⟨u,v,z,r,s,w,?_,rfl⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl|g
        · rw [← (show z=u a ∧ _ from w).1]
        exact k _ g
    obtain ⟨u,v,z,r,s,w,k,g⟩ := aux
    let u' := fun j => if j=i then x else u j
    let v' := fun j => if j=i then z else v j
    have keep (j : Nat) (hj : j∈l) : u' j=u j ∧ v' j=v j := by
      have e : j≠i := fun h => no (h ▸ hj)
      simp [u',v',e]
    refine ⟨u',v',?_,?_,?_,?_⟩
    · intro j
      by_cases eq : j=i
      · simp [u',v',eq,g]
      simpa [u',v',eq] using r j
    · intro j hj
      simp at hj
      simpa [u',v',hj.1] using s j hj.2
    · rw [traceWalk]
      exact ⟨by simp [u'],by rw [show v' i=z by simp [v']]; exact keepTracePth _ _ _ _ _ _ _ w keep⟩
    · intro j hj
      rw [(keep j hj).1,k j hj]
def drawnPth (t h : Nat → SitePth n) (y : SitePth n) : SitePth n → PairsPth → Prop
  | x, [] => x=y
  | x, (a,c)::ps => ∃ z, traceWalk t h x a z ∧ traceWalk t h x c z ∧
      (∀ i∈a, (t i).2=i) ∧ (∀ i∈c.tail, (t i).2=i) ∧ drawnPth t h y z ps
theorem keepDrawPth (ps : PairsPth) (t h u v : Nat → SitePth n) (x y : SitePth n) (q : drawnPth t h y x ps) (same : sameOnPth (bothPth ps) t h u v) : drawnPth u v y x ps := by
  induction ps generalizing x with
  | nil => exact q
  | cons d ps ih =>
    rcases d with ⟨a,c⟩
    obtain ⟨z,r,s,e,g,k⟩ := q
    have m : sameOnPth a t h u v := fun i hi => same _ (by simp [bothPth,hi])
    have o : sameOnPth c t h u v := fun i hi => same _ (by simp [bothPth,hi])
    refine ⟨z,keepTracePth _ _ _ _ _ _ _ r m,keepTracePth _ _ _ _ _ _ _ s o,?_,?_,
      ih _ k (fun i hi => same _ (by simp [bothPth,hi]))⟩
    · intro i hi; rw [(m i hi).1,e i hi]
    · intro i hi; rw [(o i (List.mem_of_mem_tail hi)).1,g i hi]
def basePth (ps : PairsPth) (y : SitePth n) (p : Fin n) : SitePth n :=
  match ps with
  | [] => (p,y.2)
  | (a,_)::_ => (p,a.headD 0)
theorem drawChainPth [NeZero n] (b : Nat → Nat) (ps : PairsPth) (d : (bothPth ps).Nodup) (ne : ∀ a∈ps, a.1≠[] ∧ a.2≠[]) (con : ∀ a∈ps, wtPth b a.1%n=wtPth b a.2%n) (y : SitePth n) (p : Fin n) (e : y.1=p+Fin.ofNat n (wtPth b (leftPth ps))) : ∃ t h : Nat → SitePth n, respects t h (fun i => Fin.ofNat n (b i)) Prod.fst ∧ drawnPth t h y (basePth ps y p) ps := by
  induction ps generalizing p with
  | nil =>
    have g : y.1=p := by simpa [leftPth,wtPth] using e
    exact ⟨fun _ => (0,0),fun i => (0+Fin.ofNat n (b i),0),fun _ => rfl,
      Prod.ext g.symm rfl⟩
  | cons a ps ih =>
    rcases a with ⟨a,c⟩
    obtain ⟨na,nc⟩ := ne (a,c) (by simp)
    rw [bothPth] at d
    obtain ⟨da,k,ua⟩ := List.nodup_append.mp d
    obtain ⟨dc,dr,uc⟩ := List.nodup_append.mp k
    let p' := p+Fin.ofNat n (wtPth b a)
    let x := basePth ((a,c)::ps) y p
    let z := basePth ps y p'
    have hz : z.1=p' := by cases ps <;> rfl
    have e' : y.1=p'+Fin.ofNat n (wtPth b (leftPth ps)) := by
      change y.1=p+Fin.ofNat n (wtPth b (a++leftPth ps)) at e
      rw [e,appendPth]
      unfold p'
      rw [assoc]
      congr 1
      exact Fin.ext (Nat.add_mod _ _ _)
    obtain ⟨t,h,q,r⟩ := ih dr (fun i g => ne _ (by simp [g]))
      (fun i g => con _ (by simp [g])) p' e'
    obtain ⟨u,v,qc,kc,tc,ic⟩ := drawLegPth b c dc nc x z
      (hz.trans (congrArg (p+·) (Fin.ext (con (a,c) (by simp))))) t h q
    obtain ⟨u',v',qa,ka,ta,ia⟩ := drawLegPth b a da na x z hz u v qc
    have m : sameOnPth c u v u' v' :=
      fun i hi => ka i fun g => ua i g i (by simp [hi]) rfl
    refine ⟨u',v',qa,z,ta,keepTracePth _ _ _ _ _ _ _ tc m,?_,?_,?_⟩
    · intro i hi
      cases a with
      | nil => contradiction
      | cons j a =>
        rcases List.mem_cons.mp hi with rfl|g
        · rw [← (show x=u' i ∧ _ from ta).1]; rfl
        exact ia _ g
    · intro i hi
      rw [(m i (List.mem_of_mem_tail hi)).1,ic i hi]
    · apply keepDrawPth _ _ _ _ _ _ _ r
      intro i hi
      have g := ka i (fun o => ua i o i (by simp [hi]) rfl)
      have k' := kc i (fun o => uc i o i hi rfl)
      exact ⟨g.1.trans k'.1,g.2.trans k'.2⟩
theorem bothPermPth (ps : PairsPth) : (bothPth ps).Perm (leftPth ps++rightPth ps) := by
  induction ps with
  | nil => exact .refl _
  | cons a ps ih =>
    apply List.perm_iff_count.mpr
    intro i
    have k := ih.count_eq i
    change (a.1++(a.2++bothPth ps)).count i =
      ((a.1++leftPth ps)++(a.2++rightPth ps)).count i
    simp only [List.count_append] at k ⊢
    omega
theorem drawnTracePth (t h : Nat → SitePth n) (ps : PairsPth) (x y : SitePth n) (g : drawnPth t h y x ps) : traceWalk t h x (leftPth ps) y ∧ traceWalk t h x (rightPth ps) y := by
  induction ps generalizing x with
  | nil => exact ⟨g,g⟩
  | cons a ps ih =>
    obtain ⟨z,u,v,_,_,w⟩ := g
    obtain ⟨r,s⟩ := ih _ w
    exact ⟨(trace_join _ _ _ _ a.1 (leftPth ps)).mpr ⟨z,u,r⟩,
      (trace_join _ _ _ _ a.2 (rightPth ps)).mpr ⟨z,v,s⟩⟩
theorem rebuildPth [NeZero n] (b : Nat → Nat) (a c : Block) (ps : PairsPth) (d : (bothPth ((a,c)::ps)).Nodup) (mass : wtPth b (bothPth ((a,c)::ps))=3*n) (ne : ∀ u∈(a,c)::ps, u.1≠[] ∧ u.2≠[]) (red : wtPth b c=wtPth b a+n) (blue : bluePth b ps) : ∃ t h : Nat → SitePth n, ∃ x : SitePth n, respects t h (fun i => Fin.ofNat n (b i)) Prod.fst ∧ drawnPth t h x x ((a,c)::ps) ∧ balanced t h (bothPth ((a,c)::ps)) ∧ traceWalk t h x (leftPth ((a,c)::ps)++rightPth ((a,c)::ps)) x := by
  rw [bothPth,appendPth,appendPth,blueMassPth _ _ blue] at mass
  have wl : wtPth b (leftPth ((a,c)::ps))=n := by
    change wtPth b (a++leftPth ps)=n
    rw [appendPth]
    omega
  let x : SitePth n := (0,a.headD 0)
  have con (d) (hd : d∈(a,c)::ps) : wtPth b d.1%n=wtPth b d.2%n := by
    rcases List.mem_cons.mp hd with rfl|m
    · simp [red]
    rw [blue d m]
  have e : x.1=0+Fin.ofNat n (wtPth b (leftPth ((a,c)::ps))) := by
    rw [wl,Fin.zero_add]
    exact Fin.ext (Nat.mod_self n).symm
  obtain ⟨t,h,q,g⟩ := drawChainPth _ _ d ne con x 0 e
  have z : drawnPth t h x x ((a,c)::ps) := g
  obtain ⟨r,s⟩ := drawnTracePth _ _ _ _ _ z
  have w := (trace_join _ _ _ _ _ _).mpr ⟨x,r,s⟩
  refine ⟨t,h,x,q,z,?_,w⟩
  intro f
  rw [flux_perm t h _ _ (bothPermPth _) f,flux_trace _ _ _ _ _ _ w,Int.sub_self]
theorem orderOnePth (a c : Block) : tot (codesPth (a,c) []) (fun _ => (-1:Int)^1) = -((factorial a.length : Int) * factorial c.length) := by
  refine (codeSignedPth (a,c) []).trans ?_
  simp [weightPth,blocksPth,factorial]
def cycPth (a : Nat) := factorial (a-1)
theorem slackCyclePth (a : Nat) (ha : 0<a) : cycPth a*a=factorial a := by
  cases a with
  | zero => contradiction
  | succ a => rw [cycPth,Nat.succ_sub_one,factorial,Nat.mul_comm]
theorem splitSlackPth (a c : Nat) (ha : 0<a) (hc : 0<c) : cycPth a * (cycPth c*c) = cycPth a * cycPth (c+1) ∧ cycPth a * (cycPth c*c) * (a*c+a) = factorial a * factorial (c+1) := by
  rw [slackCyclePth c hc]
  refine ⟨rfl,?_⟩
  rw [← Nat.mul_succ,← slackCyclePth a ha,show factorial (c+1)=(c+1)*factorial c from rfl]
  ac_rfl
def splitMainPth (n : Nat) (p : Nat × Nat) : Int :=
  (n:Int) * (cycPth p.1 * (cycPth p.2*p.2) : Nat)
def splitLossPth (p : Nat × Nat) : Int :=
  (cycPth p.1 * (cycPth p.2*p.2) * (p.1*p.2+p.1) : Nat)
def splitBasePth (n : Nat) (p : Nat × Nat) : Int :=
  (n:Int) * (cycPth p.1 * cycPth (p.2+1) : Nat) -
    (factorial p.1 * factorial (p.2+1) : Nat)
theorem baseSlackPth (n r : Nat) (hr : 0<r) (splits : List (Nat × Nat)) (pos : ∀ p∈splits, 0<p.1 ∧ 0<p.2) : (factorial r:Int) + tot splits (splitBasePth n) = (cycPth r*r : Nat) + tot splits (splitMainPth n) - tot splits splitLossPth := by
  rw [slackCyclePth r hr]
  induction splits with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨a,c⟩ := pos p (by simp)
    obtain ⟨e,g⟩ := splitSlackPth _ _ a c
    have k := ih (fun d h => pos _ (by simp [h]))
    have m : splitBasePth n p=splitMainPth n p-splitLossPth p := by
      unfold splitBasePth splitMainPth splitLossPth
      rw [g,e]
    rw [tc,tc,tc,m]
    omega
def simplePth (t h : Nat → V) (u : Block) :=
  u≠[] ∧ (u.map t).Nodup ∧ ∃ x, traceWalk t h x u x
theorem simpleMassPth [NeZero n] (t h : Nat → V) (b : Nat → Nat) (f : V → Fin n) (q : respects t h (fun i => Fin.ofNat n (b i)) f) (pos : ∀ i, 0<b i) (u : Block) (a : simplePth t h u) : n≤wtPth b u ∧ (wtPth b u=n ∨ 2*n≤wtPth b u) := by
  obtain ⟨ne,_,x,r⟩ := a
  have e := closedPth _ _ _ _ q pos _ _ ne r
  have k := propagate _ _ _ _ q _ _ _ r
  rw [comm] at k
  have g := (cycle_mod b u (n:=n)).mp (((move _ _ _).mp k.symm).trans (ai _))
  have d := gapPth (Nat.le_refl n) (positivePth b pos u ne)
    ((Nat.mod_self n).trans (Nat.dvd_iff_mod_eq_zero.mp g).symm)
  exact ⟨e,by omega⟩
theorem cycleShapePth [NeZero n] (t h : Nat → V) (b : Nat → Nat) (f : V → Fin n) (q : respects t h (fun i => Fin.ofNat n (b i)) f) (pos : ∀ i, 0<b i) (l : Block) (mass : wtPth b l=3*n) (no : noTriplePth b n l) (ws : Blocks) (perm : l.Perm ws.flatten) (cy : cycleList t h ws) : (∃ u, l.Perm u ∧ simplePth t h u) ∨ ∃ u v, l.Perm (u++v) ∧ simplePth t h u ∧ simplePth t h v ∧ wtPth b u=n ∧ wtPth b v=2*n := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have m : wtPth b ws.flatten=3*n := (time_weight _ _ _ perm.symm).trans mass
  cases ws with
  | nil => simp [wtPth] at m; omega
  | cons a ws =>
    have ha : simplePth t h a := cy a (by simp)
    obtain ⟨la,ka⟩ := simpleMassPth _ _ _ _ q pos _ ha
    cases ws with
    | nil => exact Or.inl ⟨a,by simpa using perm,ha⟩
    | cons c ws =>
      have hc : simplePth t h c := cy c (by simp)
      obtain ⟨lc,kc⟩ := simpleMassPth _ _ _ _ q pos _ hc
      cases ws with
      | nil =>
        simp only [List.flatten_cons,List.flatten_nil,List.append_nil,appendPth] at m perm
        by_cases u : wtPth b a=n
        · exact Or.inr ⟨a,c,perm,ha,hc,u,by omega⟩
        exact Or.inr ⟨c,a,perm.trans List.perm_append_comm,hc,ha,by omega,by omega⟩
      | cons d ws =>
        have hd : simplePth t h d := cy d (by simp)
        have ld := (simpleMassPth _ _ _ _ q pos _ hd).1
        simp only [List.flatten_cons,appendPth] at m perm
        exact False.elim (no a c (d++ws.flatten) (by rw [List.append_assoc]; exact perm)
          (by omega) (by omega) (by rw [appendPth]; omega))
theorem cycleHeadPth (t h : Nat → V) (u : Block) (a : simplePth t h u) (i : Nat) (hi : i∈u) : h i∈u.map t := by
  obtain ⟨_,_,x,w⟩ := a
  rcases head_seen _ _ _ _ w i hi with g|m
  · cases u with
    | nil => contradiction
    | cons j u =>
      have q : x=t j := (show x=t j ∧ _ from w).1
      simp [g,q]
  exact List.mem_map.mpr m
theorem meetingPth (t h : Nat → V) (l : Block) (conn : joined t h l) (u v : Block) (p : l.Perm (u++v)) (a : simplePth t h u) (c : simplePth t h v) : ∃ x, x∈u.map t ∧ x∈v.map t := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ a.1
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ c.1
  apply Classical.byContradiction
  intro no
  have same (k) (hk : k∈l) : t k∈u.map t ↔ h k∈u.map t := by
    rcases List.mem_append.mp (p.mem_iff.mp hk) with m|m
    · exact ⟨fun _ => cycleHeadPth _ _ _ a _ m,fun _ => List.mem_map.mpr ⟨_,m,rfl⟩⟩
    exact ⟨fun g => False.elim (no ⟨_,g,List.mem_map.mpr ⟨_,m,rfl⟩⟩),
      fun g => False.elim (no ⟨_,g,cycleHeadPth _ _ _ c _ m⟩)⟩
  exact no ⟨t j,conn (fun x => x∈u.map t) same (t i) (t j) (List.mem_map.mpr ⟨_,hi,rfl⟩),
    List.mem_map.mpr ⟨_,hj,rfl⟩⟩
theorem rotatePth (t h : Nat → V) (u : Block) (a : simplePth t h u) (x : V) (g : x∈u.map t) : ∃ v, u.Perm v ∧ (v.map t).Nodup ∧ traceWalk t h x v x := by
  obtain ⟨_,d,y,w⟩ := a
  obtain ⟨r,s,e,p,q⟩ := split_seen t h y x u w (Or.inr (List.mem_map.mp g))
  subst u
  have perm : (r++s).Perm (s++r) := List.perm_append_comm
  exact ⟨_,perm,d.perm (perm.map t),(trace_join _ _ _ _ _ _).mpr ⟨y,q,p⟩⟩
theorem connectedPth [DecidableEq V] [NeZero n] (t h : Nat → V) (b : Nat → Nat) (f : V → Fin n) (q : respects t h (fun i => Fin.ofNat n (b i)) f) (pos : ∀ i, 0<b i) (l : Block) (mass : wtPth b l=3*n) (no : noTriplePth b n l) (bal : balanced t h l) (conn : joined t h l) : (∃ u, l.Perm u ∧ simplePth t h u) ∨ ∃ x ps, l.Perm (leftPth ps++rightPth ps) ∧ ((leftPth ps).map t).Nodup ∧ ((rightPth ps).map t).Nodup ∧ chainPth t h (commonPth t (leftPth ps) (rightPth ps)) x x ps ∧ ps.length=(marksPth t (commonPth t (leftPth ps) (rightPth ps)) (leftPth ps)).length ∧ 2*ps.length≤l.length ∧ redPth b n ps := by
  obtain ⟨w,r,s⟩ := euler_tour _ _ _ bal conn (t 0)
  obtain ⟨ws,p,cy⟩ := cycle_decomposition _ _ _ _ s
  rcases cycleShapePth _ _ _ _ q pos l mass no ws (r.trans p) cy with
    a|⟨u,v,g,du,dv,wu,wv⟩
  · exact Or.inl a
  obtain ⟨x,hx,hv⟩ := meetingPth _ _ _ conn _ _ g du dv
  obtain ⟨a,pa,da,ta⟩ := rotatePth _ _ _ du _ hx
  obtain ⟨c,pc,dc,tc⟩ := rotatePth _ _ _ dv _ hv
  have ua : wtPth b a=n := (time_weight _ _ _ pa.symm).trans wu
  have vc : wtPth b c=2*n := (time_weight _ _ _ pc.symm).trans wv
  have o := g.trans (pa.append pc)
  obtain ⟨ps,ea,ec,z,j,k,d⟩ :=
    pairedPathsPth _ _ _ _ q pos _ no _ _ _ o ua vc da dc ta tc
  subst a c
  exact Or.inr ⟨x,ps,o,da,dc,z,j,k,d⟩
theorem complementPth [NeZero n] (t h : Nat → V) (b : Nat → Nat) (f : V → Fin n) (q : respects t h (fun i => Fin.ofNat n (b i)) f) (pos : ∀ i, 0<b i) (l a c : Block) (mass : wtPth b l=3*n) (no : noTriplePth b n l) (split : l.Perm (a++c)) (wa : wtPth b a=n) (bal : balanced t h c) (conn : joined t h c) : ∃ u, c.Perm u ∧ simplePth t h u := by
  obtain ⟨w,r,s⟩ := euler_tour _ _ _ bal conn (t 0)
  obtain ⟨ws,p,cy⟩ := cycle_decomposition _ _ _ _ s
  have pc := r.trans p
  have e := split.trans (pc.append_left a)
  have m : wtPth b (a++ws.flatten)=3*n := (time_weight _ _ _ e.symm).trans mass
  rw [appendPth] at m
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  cases ws with
  | nil => simp only [List.flatten_nil,show wtPth b []=0 from rfl] at m; omega
  | cons u ws =>
    have du : simplePth t h u := cy u (by simp)
    have ku := (simpleMassPth _ _ _ _ q pos _ du).1
    cases ws with
    | nil => exact ⟨u,by simpa using pc,du⟩
    | cons v ws =>
      have dv : simplePth t h v := cy v (by simp)
      have kv := (simpleMassPth _ _ _ _ q pos _ dv).1
      simp only [List.flatten_cons,appendPth] at m e
      exact False.elim (no a u (v++ws.flatten) (by rw [List.append_assoc]; exact e)
        wa (by omega) (by rw [appendPth]; omega))
theorem powerPth (b : Nat → Nat) (l : Block) (ps : PairsPth) (dl : l.Nodup) (mass : wtPth b l=3*n) (q : l.Perm (leftPth ps++rightPth ps)) (red : redPth b n ps) (ne : ∀ a∈ps, a.1≠[]) (F : Blocks) (all : ∀ a : Block, a.Nodup → a ⊆ l → wtPth b a=n → ∃ c∈F, a.Perm c) : 2^(ps.length-1) ≤ F.length := by
  obtain ⟨u,d,v,e,blue,g⟩ := red
  subst ps
  have p : (u++d::v).Perm (d::(u++v)) := List.perm_middle
  have bperm : (bothPth (u++d::v)).Perm (bothPth (d::(u++v))) := by
    have aux (xs : PairsPth) :
        bothPth xs=(xs.map fun a => a.1++a.2).flatten := by
      induction xs with
      | nil => rfl
      | cons a xs ih =>
        change a.1++(a.2++bothPth xs)=_
        simp [ih]
    rw [aux,aux]
    exact (p.map _).flatten
  have z : l.Perm (d.2++(d.1++bothPth (u++v))) :=
    ((q.trans (bothPermPth _).symm).trans bperm).trans
      (List.perm_append_comm_assoc d.1 d.2 _)
  rw [p.length_eq,List.length_cons,Nat.succ_sub_one]
  apply orderBoundPth _ _ _ _ _ dl mass z g blue _ _ all
  exact fun a h => ne a (p.mem_iff.mpr (by simp [h]))
def splitTermPth (n : Nat) (a : PairPth) : Int :=
  (n:Int) * cycPth a.1.length * cycPth a.2.length
def basicPth (n : Nat) (l : Block) (F : PairsPth) :=
  (cycPth l.length:Int) +
    tot F (fun a => splitTermPth n a - factorial a.1.length * (factorial a.2.length : Int))
def signedWordsPth (r : PairPth) (ps : PairsPth) :=
  tot (codesPth r ps) (fun _ => (-1:Int)^(ps.length+1))
theorem sumCodesPth (n : Nat) (l : Block) (F : PairsPth) (higher : List (PairPth × PairsPth)) : (cycPth l.length:Int) + tot F (splitTermPth n) + tot F (fun a => signedWordsPth a []) + tot higher (fun d => signedWordsPth d.1 d.2) = basicPth n l F + tot higher (fun d => (-1:Int)^(d.2.length+1) * factorial d.2.length * weightPth (blocksPth d.1 d.2)) := by
  have g : (fun d : PairPth × PairsPth => signedWordsPth d.1 d.2) =
      (fun d => (-1:Int)^(d.2.length+1) * factorial d.2.length *
      weightPth (blocksPth d.1 d.2)) := by
    funext d
    exact codeSignedPth _ _
  rw [g]
  unfold basicPth
  induction F with
  | nil => simp
  | cons a F ih =>
    have e : signedWordsPth a [] = -((factorial a.1.length:Int)*factorial a.2.length) :=
      orderOnePth a.1 a.2
    simp only [tc,e]
    omega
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
theorem dTot_flat {α β : Type} (l : List α) (g : α → List β) (f : β → Int) : tot (l.flatMap g) f = tot l (fun a => tot (g a) f) := by
  induction l <;> simp_all [tot]
theorem dTot_congr {α : Type} (l : List α) (f g : α → Int) (e : ∀ i ∈ l, f i = g i) : tot l f = tot l g := by
  unfold tot
  rw [List.map_congr_left e]
theorem dTot_mul {α : Type} (l : List α) (f : α → Int) (c : Int) : tot l (fun i => c * f i) = c * tot l f := by
  induction l <;> simp_all [Int.mul_add]
theorem dTot_add {α : Type} (l : List α) (f g : α → Int) : tot l (fun i => f i + g i) = tot l f + tot l g := by
  induction l <;> simp_all only [tc,tn] <;> omega
theorem dTot_zero {α : Type} (l : List α) (f : α → Int) (e : ∀ i ∈ l, f i = 0) : tot l f = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [tc,e a (by simp),ih (fun i hi => e i (by simp [hi])),Int.add_zero]
theorem dCut_perm (u : Block) (p : Block × Block) (hp : p ∈ cuts u) : u.Perm (p.1 ++ p.2) := by
  induction u generalizing p with
  | nil => simp [cuts] at hp; simp [hp]
  | cons a u ih =>
    simp only [cuts,List.mem_append,List.mem_map] at hp
    rcases hp with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
    · exact (ih _ hv).cons a
    · exact ((ih _ hv).cons a).trans List.perm_middle.symm
variable {α : Type} [DecidableEq α]
theorem dCut_counts (x : Nat → α) (u : Block) (p : Block × Block) (hp : p ∈ cuts u) (z : α) : dCount x u z = dCount x p.1 z + dCount x p.2 z := by
  unfold dCount
  rw [((dCut_perm u p hp).map x).count_eq,List.map_append,List.count_append]
theorem dSame_count (x : Nat → α) (u : Block) (z : α) (h : dSame x u z) (w : α) :
    dCount x u w = if z=w then u.length else 0 := by
  induction u with
  | nil => simp [dCount]
  | cons a u ih =>
    have e := ih (fun i hi => h i (by simp [hi]))
    unfold dCount at *
    simp only [List.map_cons,List.count_cons,beq_iff_eq,h a (by simp),e,List.length_cons]
    split <;> omega
open scoped Classical in
omit [DecidableEq α] in
theorem dTerm_cons (x y : Nat → α) (a : Nat) (t h : Block) (ds : DShape) :
    dTerm x y ((a::t,h)::ds) =
    if dSame x t (x a) ∧ dSame y h (x a) then
      dWeight (t.length+1) * dTerm x y ds else 0 := by
  classical
  have e : dLocal x y ((a::t,h)::ds) ↔
      (dSame x t (x a) ∧ dSame y h (x a)) ∧ dLocal x y ds := by
    simp [dLocal,dSame,and_assoc]
  simp only [dTerm,e,dProd,List.map_cons,List.prod_cons,List.length_cons]
  by_cases hu : dSame x t (x a) ∧ dSame y h (x a) <;> simp only [hu,true_and,false_and,ite_false,ite_true]
  split <;> simp
theorem dLocal_balanced (x y : Nat → α) (k : Nat) (t h : Block) (ds : DShape) (hd : ds ∈ dShapes k t h) (hl : dLocal x y ds) (z : α) : dCount x t z = dCount y h z := by
  induction k generalizing t h ds with
  | zero =>
    cases t with
    | nil =>
      by_cases e : h=[]
      · simp [e,dCount]
      · simp [dShapes,e] at hd
    | cons => simp [dShapes] at hd
  | succ k ih =>
    cases t with
    | nil =>
      by_cases e : h=[]
      · simp [e,dCount]
      · simp [dShapes,e] at hd
    | cons a t =>
      simp only [dShapes,List.mem_flatMap] at hd
      obtain ⟨p,hp,q,hq,d⟩ := hd
      split at d
      · rename_i size
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp d
        obtain ⟨w,ht,hh⟩ := hl _ (by simp; exact Or.inl rfl)
        have rest := ih p.2 q.2 r hr (fun v hv => hl v (by simp [hv]))
        have cp : (a::t).Perm ((a::p.1)++p.2) := (dCut_perm t p hp).cons a
        have cq := dCut_perm h q hq
        unfold dCount
        rw [(cp.map x).count_eq,(cq.map y).count_eq,List.map_append,List.map_append,
          List.count_append,List.count_append]
        change dCount x (a::p.1) z + dCount x p.2 z = dCount y q.1 z + dCount y q.2 z
        rw [dSame_count x (a::p.1) w ht,
          dSame_count y q.1 w hh,rest,List.length_cons,size]
      · simp at d
def dBinSum : Nat → (Nat → Int) → Int
  | 0, f => f 0
  | k+1, f => dBinSum k (fun i => f (i+1)) + dBinSum k f
open scoped Classical in
theorem dCut_choose (x : Nat → α) (u : Block) (z : α) (f : Nat → Int) :
    tot (cuts u) (fun p => if dSame x p.1 z then f p.1.length else 0) =
      dBinSum (dCount x u z) f := by
  induction u generalizing f with
  | nil => simp [cuts,dSame,dCount,dBinSum]
  | cons a u ih =>
    have e (v) : dSame x (a::v) z ↔ x a=z ∧ dSame x v z := by simp [dSame]
    have c : dCount x (a::u) z = dCount x u z + if x a=z then 1 else 0 := by
      simp [dCount,List.count_cons]
    rw [c,cuts]
    have cat {β : Type} (l r : List β) (g : β → Int) :
        tot (l++r) g = tot l g + tot r g := by simp [tot]
    have mp {β : Type} (l : List β) (j : β → Block × Block) (g : Block × Block → Int) :
        tot (l.map j) g = tot l (fun i => g (j i)) := by simp [tot,Function.comp_def]
    by_cases q : x a=z
    · simp only [cat,mp,e,q,true_and,List.length_cons,ih,ite_true,dBinSum]
      rw [ih (fun i => f (i+1))]
    · simp only [cat,mp,e,q,false_and,ite_false,ih,Nat.add_zero]
      rw [dTot_zero _ _ (fun _ _ => rfl),Int.zero_add]
theorem dBin_local (q : Nat) (hq : q ≤ 2) :
    dBinSum q (fun i => dBinSum (q+1) (fun j =>
      if i+1 = j then dWeight (i+1) else 0)) = 1 := by
  have h : q=0 ∨ q=1 ∨ q=2 := by omega
  rcases h with rfl|rfl|rfl <;> rfl
theorem dTail_counts (x : Nat → α) (a : Nat) (t : Block) (p : Block × Block) (hp : p ∈ cuts t) (z : α) : dCount x (a::t) z = dCount x (a::p.1) z + dCount x p.2 z := by
  have cp : (a::t).Perm ((a::p.1)++p.2) := (dCut_perm t p hp).cons a
  unfold dCount
  rw [(cp.map x).count_eq,List.map_append,List.count_append]
theorem dRefinements_one (x y : Nat → α) (k : Nat) (t h : Block) (lk : t.length ≤ k) (bal : ∀ z, dCount x t z = dCount y h z) (cap : ∀ z, dCount x t z ≤ 3) : tot (dShapes k t h) (dTerm x y) = 1 := by
  classical
  have emp (b : Block) (u : ∀ z, dCount x [] z = dCount y b z) : b=[] := by
    cases b with
    | nil => rfl
    | cons a l =>
      have := u (y a)
      simp [dCount] at this
  induction k generalizing t h with
  | zero =>
    have : t=[] := List.length_eq_zero_iff.mp (by omega)
    subst t
    simp [dShapes,emp h bal,dTerm,dLocal,dProd]
  | succ k ih =>
    cases t with
    | nil => simp [dShapes,emp h bal,dTerm,dLocal,dProd]
    | cons a t =>
      simp only [List.length_cons] at lk
      have ct : dCount x (a::t) (x a) = dCount x t (x a)+1 := by
        simp [dCount]
      have q : dCount x t (x a) ≤ 2 := by have := cap (x a); omega
      rw [dShapes,dTot_flat,← dBin_local _ q,← dCut_choose]
      apply dTot_congr
      intro p hp
      rw [dTot_flat,← ct,bal,← dCut_choose]
      by_cases u : dSame x p.1 (x a)
      · simp only [u,ite_true]
        apply dTot_congr
        intro r hr
        by_cases e : p.1.length+1 = r.1.length
        · rw [ite_eq_left_of_eq_true _ _ (eq_true e)]
          simp only [show ∀ (l : List DShape) (v : DVtx), tot (l.map (v::·)) (dTerm x y) =
            tot l (fun d => dTerm x y (v::d)) from fun _ _ => by simp [tot,Function.comp_def],
            dTerm_cons,u,true_and]
          by_cases v : dSame y r.1 (x a)
          · simp only [v,ite_true,dTot_mul]
            have lb := (split_data t p hp).2
            have eq (z) : dCount x p.2 z = dCount y r.2 z := by
              have w := bal z
              have ua : dSame x (a::p.1) (x a) := by simp [dSame] at u ⊢; exact u
              rw [dTail_counts x a t p hp,dCut_counts y h r hr,
                dSame_count x _ _ ua,dSame_count y _ _ v,List.length_cons,e] at w
              omega
            have le (z) : dCount x p.2 z ≤ 3 := by
              have w := cap z
              rw [dTail_counts x a t p hp] at w
              omega
            rw [ih _ _ (by omega) eq le,Int.mul_one]
            simp [e]
          · simp only [v,ite_false]
            exact dTot_zero _ _ (fun _ _ => rfl)
        · simp [e]
      · simp only [u,ite_false]
        apply dTot_zero
        intro r _
        split
        · simp only [tot,List.map_map,Function.comp_def,dTerm_cons,u,false_and,ite_false]
          exact dTot_zero _ (fun _ => 0) (fun _ _ => rfl)
        · rfl
theorem dRefinements_zero (x y : Nat → α) (k : Nat) (t h : Block) (bal : ¬ ∀ z, dCount x t z = dCount y h z) : tot (dShapes k t h) (dTerm x y) = 0 := by
  apply dTot_zero
  intro ds hd
  have nl : ¬ dLocal x y ds := fun hl => bal (dLocal_balanced x y k t h ds hd hl)
  simp [dTerm,nl]
variable {n : Nat} [NeZero n]
abbrev DStarts (n : Nat) := Nat → Fin n
def dEnd (b : Times) (x : DStarts n) : DStarts n := fun i => x i + Fin.ofNat n (b i)
def dUpd (a : Nat) (p : Fin n) (x : DStarts n) : DStarts n :=
  fun i => if i=a then p else x i
def dFree (n : Nat) [NeZero n] : Block → (DStarts n → Int) → Int
  | [], f => f (fun _ => 0)
  | a::u, f => S fun p => dFree n u (fun x => f (dUpd a p x))
theorem dFree_add (u : Block) (f g : DStarts n → Int) : dFree n u (fun x => f x + g x) = dFree n u f + dFree n u g := by
  induction u generalizing f g with
  | nil => rfl
  | cons a u ih =>
    rw [dFree,dFree,dFree,← sadd]
    congr 1
    funext p
    exact ih _ _
theorem dFree_zero (u : Block) : dFree n u (fun _ => 0) = 0 := by
  have e := dFree_add (n:=n) u (fun _ => 0) (fun _ => 0)
  simp only [Int.zero_add] at e
  omega
theorem dFree_tot {β : Type} (u : Block) (l : List β) (f : DStarts n → β → Int) : dFree n u (fun x => tot l (f x)) = tot l (fun i => dFree n u (fun x => f x i)) := by
  induction l with
  | nil => simp [dFree_zero]
  | cons a l ih => simp only [tc,dFree_add,ih]
theorem dFree_mul (u : Block) (f : DStarts n → Int) (c : Int) : dFree n u (fun x => c * f x) = c * dFree n u f := by
  induction u generalizing f with
  | nil => rfl
  | cons a u ih =>
    rw [dFree,dFree,← smul]
    congr 1
    funext p
    exact ih _
def dFlux (b : Times) (u : Block) (x : DStarts n) (z : Fin n) :=
  tot u (fun i => hit (x i) z - hit (dEnd b x i) z)
theorem dFlux_cons (b : Times) (a : Nat) (u : Block) (ha : a ∉ u) (x : DStarts n) (p z : Fin n) : dFlux b (a::u) (dUpd a p x) z = (hit p z - hit (p + Fin.ofNat n (b a)) z) + dFlux b u x z := by
  unfold dFlux
  rw [tc]
  congr 1
  · simp [dEnd,dUpd]
  · apply dTot_congr
    intro i hi
    have ne : i ≠ a := by rintro rfl; contradiction
    simp [dEnd,dUpd,ne]
open scoped Classical in
theorem dBal_free (b : Times) (u : Block) (nd : u.Nodup) (f : Profile n) :
    Bal (u.map fun i => Fin.ofNat n (b i)) f =
    dFree n u (fun x => if ∀ z, f z + dFlux b u x z = 0 then 1 else 0) := by
  induction u generalizing f with
  | nil => simp [bal_nil,dFree,dFlux]
  | cons a u ih =>
    obtain ⟨ha,hu⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,Bal,dFree]
    congr 1
    funext p
    rw [ih hu]
    simp only [dFlux_cons b a u ha,stepD,Int.add_assoc]
theorem dFlux_zero (b : Times) (u : Block) (x : DStarts n) : (∀ z, dFlux b u x z = 0) ↔ ∀ z, dCount x u z = dCount (dEnd b x) u z := by
  have eq (z : Fin n) : dFlux b u x z =
      outCount x u z - outCount (dEnd b x) u z := by
    unfold dFlux outCount
    induction u <;> simp_all only [tn,tc,hit] <;> omega
  simp only [eq,out_count_eq,dCount,Int.sub_eq_zero,Int.ofNat_inj]
theorem dFlux_cap (b : Times) (u : Block) (x : DStarts n) (pos : ∀ i, 0 < b i) (mass3 : (u.map b).sum ≤ 3*n) (bal : ∀ z, dCount x u z = dCount (dEnd b x) u z) (z : Fin n) : dCount x u z ≤ 3 := by
  have a : balanced x (dEnd b x) u := by
    rw [balance_counts]
    intro v
    rw [out_count_eq,out_count_eq]
    exact congrArg Int.ofNat (bal v)
  have r : respects x (dEnd b x) (fun i => Fin.ofNat n (b i)) id := fun _ => rfl
  have q := diagram_degree x _ b u a pos id r z
  have e : tot u (fun i => (b i : Int)) = ((u.map b).sum : Int) := by
    clear mass3 bal a q
    induction u <;> simp_all
  rw [out_count_eq,e] at q
  have qn : n * dCount x u z ≤ (u.map b).sum := by
    unfold dCount
    exact_mod_cast q
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  by_cases h : dCount x u z ≤ 3
  · exact h
  have v := Nat.mul_lt_mul_of_pos_left (show 3 < dCount x u z by omega) hn
  rw [Nat.mul_comm 3] at mass3
  omega
open scoped Classical in
noncomputable def dAssignments (n : Nat) [NeZero n] (b : Times) (u : Block) (ds : DShape) :=
  dFree n u (fun x => if dLocal x (dEnd b x) ds then 1 else 0)
theorem dExpansion (b : Times) (u : Block) (nd : u.Nodup) (pos : ∀ i, 0 < b i) (mass3 : (u.map b).sum ≤ 3*n) : Bal (u.map fun i => Fin.ofNat n (b i)) (fun _ => (0 : Int)) = tot (dShapes u.length u u) (fun ds => dProd ds * dAssignments n b u ds) := by
  classical
  rw [dBal_free b u nd]
  have e (x : DStarts n) : (if ∀ z, 0 + dFlux b u x z = 0 then (1:Int) else 0) =
      tot (dShapes u.length u u) (dTerm x (dEnd b x)) := by
    simp only [Int.zero_add,dFlux_zero]
    split
    · rename_i hb
      exact (dRefinements_one _ _ _ _ _ (Nat.le_refl _) hb
        (dFlux_cap b u x pos mass3 hb)).symm
    · rename_i hb
      exact (dRefinements_zero _ _ _ _ _ hb).symm
  simp only [e]
  rw [dFree_tot u _ (fun x => dTerm x (dEnd b x))]
  apply dTot_congr
  intro ds _
  rw [dAssignments,← dFree_mul]
  congr 1
  funext x
  simp [dTerm]
  split <;> simp
theorem dUnanchor (as : List Nat) (a : Nat) (m : a + as.sum = 2*n+1) : Bal (((a::as) ++ [n-1]).map (Fin.ofNat n)) (fun _ => 0) = (n:Int) * placements as (arc (0 : Fin n) a) := by
  rw [cover_balance _ _ (by rw [mass]; omega),List.map_append,List.map_cons,
    List.map_cons,List.map_nil,List.cons_append,Bal,← scon (n:=n)]
  congr 1
  funext p
  have eq : stepD (fun _ => 0) (Fin.ofNat n a) p =
      rot (inv p) (D (arc (0 : Fin n) a)) := by
    funext z
    have h (j : Fin n) : hit (p+j) z = hit j (z+inv p) := by
      simp only [hit,comm p j,move j p z]
    simp only [stepD,rot,darc,Fin.zero_add,Int.zero_add,h]
    simpa only [Fin.add_zero] using congrArg (fun t => t-hit (Fin.ofNat n a) (z+inv p)) (h 0)
  rw [eq,bal_rot]
theorem dCoverage_expansion (b : Times) (u : Block) (nd : u.Nodup) (pos : ∀ i, 0 < b i) (as : List Nat) (a : Nat) (m : a + as.sum = 2*n+1) (labels : u.map b = (a::as) ++ [n-1]) : (n:Int) * placements as (arc (0 : Fin n) a) = tot (dShapes u.length u u) (fun ds => dProd ds * dAssignments n b u ds) := by
  have mass3 : (u.map b).sum ≤ 3*n := by
    have := Nat.pos_of_ne_zero (NeZero.ne n)
    rw [labels,List.sum_append,List.sum_cons,List.sum_singleton]
    omega
  rw [← dExpansion b u nd pos mass3,← dUnanchor as a m,← labels,List.map_map]
  rfl
def dMono {β : Type} (c : Nat → β) (ds : DShape) := dLocal c c ds
def dFlag (r : Block) (i : Nat) : Bool := decide (i ∈ r)
def dConn (r : Block) (ds : DShape) :=
  ∀ c : Nat → Bool, dMono c ds → ∀ i ∈ r, ∀ j ∈ r, c i = c j
theorem dShape_data (k : Nat) (u v : Block) (ds : DShape) (h : ds ∈ dShapes k u v) : u.Perm (ds.flatMap Prod.fst) ∧ v.Perm (ds.flatMap Prod.snd) ∧ ∀ w ∈ ds, w.1 ≠ [] ∧ w.1.length=w.2.length := by
  induction k generalizing u v ds with
  | zero =>
    cases u with
    | nil =>
      by_cases e : v=[]
      · simp [dShapes,e] at h; simp [e,h]
      · simp [e,dShapes] at h
    | cons => simp [dShapes] at h
  | succ k ih =>
    cases u with
    | nil =>
      by_cases e : v=[]
      · simp [dShapes,e] at h; simp [e,h]
      · simp [e,dShapes] at h
    | cons a u =>
      simp only [dShapes,List.mem_flatMap] at h
      obtain ⟨p,hp,q,hq,d⟩ := h
      split at d
      · rename_i size
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp d
        obtain ⟨ht,hh,hw⟩ := ih p.2 q.2 r hr
        refine ⟨?_,?_,?_⟩
        · exact ((dCut_perm u p hp).cons a).trans ((ht.append_left p.1).cons a)
        · exact (dCut_perm v q hq).trans (hh.append_left q.1)
        · intro w h
          rcases List.mem_cons.mp h with rfl|he
          · exact ⟨by simp,size⟩
          · exact hw _ he
      · simp at d
theorem dShape_support (u : Block) (ds : DShape) (hd : ds ∈ dShapes u.length u u) (v : DVtx) (hv : v ∈ ds) : v.1 ⊆ u ∧ v.2 ⊆ u := by
  obtain ⟨p,q,_⟩ := dShape_data _ _ _ _ hd
  exact ⟨fun _ h => p.mem_iff.mpr (List.mem_flatMap.mpr ⟨v,hv,h⟩),
    fun _ h => q.mem_iff.mpr (List.mem_flatMap.mpr ⟨v,hv,h⟩)⟩
theorem dLocal_pair {A B : Type} (x y : Nat → A) (z w : Nat → B) (ds : DShape) : dLocal (fun i => (x i,z i)) (fun i => (y i,w i)) ds ↔ dLocal x y ds ∧ dLocal z w ds := by
  constructor
  · intro h
    constructor
    · intro v hv
      obtain ⟨a,t,r⟩ := h v hv
      exact ⟨a.1,fun i hi => congrArg Prod.fst (t i hi),fun i hi => congrArg Prod.fst (r i hi)⟩
    · intro v hv
      obtain ⟨a,t,r⟩ := h v hv
      exact ⟨a.2,fun i hi => congrArg Prod.snd (t i hi),fun i hi => congrArg Prod.snd (r i hi)⟩
  · rintro ⟨l,r⟩ v hv
    obtain ⟨a,t,h⟩ := l v hv
    obtain ⟨b,p,q⟩ := r v hv
    exact ⟨(a,b),fun i hi => Prod.ext (t i hi) (p i hi),fun i hi => Prod.ext (h i hi) (q i hi)⟩
theorem dMono_map {A B : Type} (x : Nat → A) (g : A → B) (ds : DShape) (h : dMono x ds) : dMono (fun i => g (x i)) ds := by
  intro v hv
  obtain ⟨a,t,r⟩ := h v hv
  exact ⟨g a,fun i hi => congrArg g (t i hi),fun i hi => congrArg g (r i hi)⟩
theorem dMono_eq {A : Type} (x y : Nat → A) (u : Block) (ds : DShape) (hd : ds ∈ dShapes u.length u u) (eq : ∀ i ∈ u, x i = y i) (h : dMono x ds) : dMono y ds := by
  intro v hv
  obtain ⟨a,t,r⟩ := h v hv
  obtain ⟨p,q⟩ := dShape_support u ds hd v hv
  exact ⟨a,fun i hi => (eq i (p hi)).symm.trans (t i hi),
    fun i hi => (eq i (q hi)).symm.trans (r i hi)⟩
theorem dPerm_pair (u r s : Block) (p : u.Perm (r++s)) (d : ∀ i ∈ s, i ∉ r) (x y : Nat → α) : (u.map (fun i => (dFlag r i,x i))).Perm (u.map (fun i => (dFlag r i,y i))) ↔ (r.map x).Perm (r.map y) ∧ (s.map x).Perm (s.map y) := by
  have decomp (z : Nat → α) : (u.map (fun i => (dFlag r i,z i))).Perm
      ((r.map fun i => (true,z i)) ++ (s.map fun i => (false,z i))) := by
    have q := p.map (fun i => (dFlag r i,z i))
    rw [List.map_append] at q
    have a : r.map (fun i => (dFlag r i,z i)) = r.map (fun i => (true,z i)) :=
      List.map_congr_left fun i hi => by simp [dFlag,hi]
    have b : s.map (fun i => (dFlag r i,z i)) = s.map (fun i => (false,z i)) :=
      List.map_congr_left fun i hi => by simp [dFlag,d i hi]
    rwa [a,b] at q
  have enc (v : Block) (z : Nat → α) (f g : Bool) (w : α) :
      (v.map fun i => (f,z i)).count (g,w) = if f=g then (v.map z).count w else 0 := by
    induction v with
    | nil => simp
    | cons a v ih =>
      simp only [List.map_cons,List.count_cons,beq_iff_eq,Prod.mk.injEq,ih]
      by_cases e : f=g <;> simp [e]
  constructor
  · intro h
    have m := (decomp x).symm.trans (h.trans (decomp y))
    constructor
    · apply List.perm_iff_count.mpr
      intro a
      simpa only [List.count_append,enc,ite_true,Bool.false_eq_true,ite_false,Nat.add_zero]
        using m.count_eq (a:=(true,a))
    · apply List.perm_iff_count.mpr
      intro a
      simpa only [List.count_append,enc,ite_true,Bool.true_eq_false,ite_false,Nat.zero_add]
        using m.count_eq (a:=(false,a))
  · rintro ⟨a,b⟩
    refine (decomp x).trans (List.Perm.trans ?_ (decomp y).symm)
    simpa only [List.map_map,Function.comp_def] using
      (a.map (fun i => (true,i))).append (b.map (fun i => (false,i)))
theorem dColor_cap (b : Times) (u : Block) (x : DStarts n) (c : Nat → α) (pos : ∀ i, 0 < b i) (mass3 : (u.map b).sum ≤ 3*n) (bal : (u.map fun i => (c i,x i)).Perm (u.map fun i => (c i,dEnd b x i))) (z : α × Fin n) : dCount (fun i => (c i,x i)) u z ≤ 3 := by
  have p : (u.map x).Perm (u.map (dEnd b x)) := by
    simpa only [List.map_map,Function.comp_def] using bal.map Prod.snd
  have h := dFlux_cap b u x pos mass3 p.count_eq z.2
  suffices dCount (fun i => (c i,x i)) u z ≤ dCount x u z.2 by omega
  clear h p bal mass3
  unfold dCount
  induction u with
  | nil => exact Nat.le_refl _
  | cons a u ih =>
    simp only [List.map_cons,List.count_cons,beq_iff_eq]
    split
    · rename_i e
      rw [show x a=z.2 from congrArg Prod.snd e]
      simp [ih]
    · split <;> omega
open scoped Classical in
noncomputable def dRefine (b : Times) (u : Block) (x : DStarts n) (P : DShape → Prop) :=
  tot (dShapes u.length u u) fun ds => if P ds then dTerm x (dEnd b x) ds else 0
open scoped Classical in
theorem dColor_eval (b : Times) (u : Block) (x : DStarts n) (c : Nat → α)
    (pos : ∀ i, 0 < b i) (mass3 : (u.map b).sum ≤ 3*n) :
    dRefine b u x (dMono c) =
      if (u.map fun i => (c i,x i)).Perm (u.map fun i => (c i,dEnd b x i)) then 1 else 0 := by
  let t := fun i => (c i,x i)
  let h := fun i => (c i,dEnd b x i)
  have eq : dRefine b u x (dMono c) =
      tot (dShapes u.length u u) (dTerm t h) := by
    apply dTot_congr
    intro ds _
    simp only [dTerm,t,h,dLocal_pair,dMono]
    by_cases e : dLocal c c ds <;> simp [e]
  rw [eq]
  split
  · rename_i e
    exact dRefinements_one _ _ _ _ _ (Nat.le_refl _) e.count_eq
      (dColor_cap b u x c pos mass3 e)
  · rename_i e
    exact dRefinements_zero _ _ _ _ _ (fun h => e (List.perm_iff_count.mpr h))
theorem dRefine_congr (b : Times) (u : Block) (x : DStarts n) (P Q : DShape → Prop) (e : ∀ ds ∈ dShapes u.length u u, P ds ↔ Q ds) : dRefine b u x P = dRefine b u x Q := by
  apply dTot_congr
  intro ds hd
  by_cases p : P ds
  · simp only [p,(e ds hd).mp p,ite_true]
  · simp only [p,mt (e ds hd).mpr p,ite_false]
theorem dRefine_sub (b : Times) (u : Block) (x : DStarts n) (P Q : DShape → Prop) : dRefine b u x (fun d => P d ∧ ¬Q d) = dRefine b u x P - dRefine b u x (fun d => P d ∧ Q d) := by
  unfold dRefine
  have s {A : Type} (l : List A) (f g : A → Int) :
      tot l f - tot l g = tot l (fun i => f i - g i) := by
    induction l <;> simp_all only [tc,tn] <;> omega
  rw [s]
  apply dTot_congr
  intro d _
  by_cases p : P d <;> by_cases q : Q d <;> simp [p,q]
theorem dCut_filter (u : Block) (c : Nat → Bool) : (u.filter c,u.filter fun i => !c i) ∈ cuts u := by
  induction u with
  | nil => simp [cuts]
  | cons a u ih =>
    rw [cuts]
    by_cases h : c a
    · simp only [List.filter_cons,h,ite_true,Bool.not_true,Bool.false_eq_true,ite_false]
      exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,ih,rfl⟩))
    · simp only [List.filter_cons,h,Bool.not_false,ite_true]
      exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,ih,rfl⟩))
def dTests (r : Block) :=
  (cuts r).filter fun p => p.1 != [] && p.2 != []
def dNone (l : List (Block × Block)) (ds : DShape) :=
  ∀ p ∈ l, ¬dMono (dFlag p.1) ds
theorem dCut_disjoint (u : Block) (p : Block × Block) (m : p ∈ cuts u) (nd : u.Nodup) : ∀ i ∈ p.2, i ∉ p.1 := by
  have h := (List.nodup_append.mp ((dCut_perm _ _ m).nodup nd)).2.2
  exact fun i hi hi' => h _ hi' _ hi rfl
theorem dTests_eq (r : Block) (ds : DShape) (nd : r.Nodup) (m : dMono (dFlag r) ds) : dConn r ds ↔ dNone (dTests r) ds := by
  constructor
  · intro h p hp mono
    obtain ⟨hc,ht⟩ := List.mem_filter.mp hp
    simp only [Bool.and_eq_true,bne_iff_ne] at ht
    have d := dCut_disjoint r p hc nd
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ ht.1
    obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ ht.2
    have a := (dCut_perm _ _ hc).symm.subset
    have e := h _ mono i (a (List.mem_append.mpr (.inl hi))) j (a (List.mem_append.mpr (.inr hj)))
    simp [dFlag,hi,d _ hj] at e
  · intro h c mono i hi j hj
    have q : dMono (dFlag (r.filter c)) ds := by
      have t := (dLocal_pair _ _ _ _ ds).mpr ⟨m,mono⟩
      have eq : dFlag (r.filter c) = fun k => (dFlag r k && c k) := by
        funext k
        simp [dFlag]
      rw [eq]
      exact dMono_map _ (fun p => p.1 && p.2) _ t
    have aux (x y : Nat) (hx : x ∈ r) (hy : y ∈ r) (u : c x = true)
        (v : c y = false) : False := by
      have a : r.filter c ≠ [] := List.ne_nil_of_mem (List.mem_filter.mpr ⟨hx,u⟩)
      have b : (r.filter fun k => !c k) ≠ [] :=
        List.ne_nil_of_mem (List.mem_filter.mpr ⟨hy,by simp [v]⟩)
      exact h _ (List.mem_filter.mpr ⟨dCut_filter r c,by simp [a,b]⟩) q
    cases e : c i <;> cases f : c j
    · rfl
    · exact (aux j i hj hi f e).elim
    · exact (aux i j hi hj e f).elim
    · rfl
theorem dMass_cut (b : Times) (u r s : Block) (p : u.Perm (r++s)) : (u.map b).sum = (r.map b).sum + (s.map b).sum := by
  rw [(p.map b).sum_nat,List.map_append,List.sum_append]
theorem dMono_full (r : Block) (ds : DShape) (h : ds ∈ dShapes r.length r r) : dMono (dFlag r) ds := by
  intro v hv
  obtain ⟨p,q⟩ := dShape_support r ds h v hv
  exact ⟨true,fun _ hi => by simp [dFlag,p hi],fun _ hi => by simp [dFlag,q hi]⟩
theorem dFactor_base (b : Times) (u r s : Block) (p : u.Perm (r++s)) (d : ∀ i ∈ s, i ∉ r) (x : DStarts n) (c : Nat → List Bool) (flatS : ∀ i ∈ s, ∀ j ∈ s, c i=c j) (pos : ∀ i, 0 < b i) (m : (u.map b).sum ≤ 3*n) : dRefine b u x (fun ds => dMono (dFlag r) ds ∧ dMono c ds) = dRefine b r x (dMono c) * dRefine b s x (fun _ => True) := by
  classical
  have z := dMass_cut b _ _ _ p
  have aux : dRefine b s x (fun _ => True) = dRefine b s x (dMono c) := by
    apply dRefine_congr
    intro ds hd
    refine ⟨fun _ v hv => ?_,fun _ => trivial⟩
    obtain ⟨ht,hh⟩ := dShape_support s ds hd v hv
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ ((dShape_data _ _ _ _ hd).2.2 v hv).1
    exact ⟨c i,fun _ h => flatS _ (ht h) _ (ht hi),fun _ h => flatS _ (hh h) _ (ht hi)⟩
  have both (ds) : dMono (dFlag r) ds ∧ dMono c ds ↔
      dMono (fun i => (dFlag r i,c i)) ds := (dLocal_pair _ _ _ _ _).symm
  rw [aux,dRefine_congr _ _ _ _ _ (fun ds _ => both ds),
    dColor_eval b u x _ pos m,dColor_eval b r x c pos (by omega),
    dColor_eval b s x c pos (by omega)]
  have assocP (y : DStarts n) :
      (u.map fun i => ((dFlag r i,c i),x i)).Perm (u.map fun i => ((dFlag r i,c i),y i)) ↔
      (u.map fun i => (dFlag r i,c i,x i)).Perm (u.map fun i => (dFlag r i,c i,y i)) := by
    constructor
    · intro h
      simpa only [List.map_map,Function.comp_def] using h.map (fun a => (a.1.1,a.1.2,a.2))
    · intro h
      simpa only [List.map_map,Function.comp_def] using h.map (fun a => ((a.1,a.2.1),a.2.2))
  simp only [assocP,dPerm_pair u r s p d]
  split <;> split <;> split <;> simp_all
theorem dFactor_tests (b : Times) (u r s : Block) (p : u.Perm (r++s)) (d : ∀ i ∈ s, i ∉ r) (x : DStarts n) (c : Nat → List Bool) (flatS : ∀ i ∈ s, ∀ j ∈ s, c i=c j) (pos : ∀ i, 0 < b i) (m : (u.map b).sum ≤ 3*n) (l : List (Block × Block)) (sub : ∀ a ∈ l, a.1 ⊆ r) : dRefine b u x (fun ds => (dMono (dFlag r) ds ∧ dMono c ds) ∧ dNone l ds) = dRefine b r x (fun ds => dMono c ds ∧ dNone l ds) * dRefine b s x (fun _ => True) := by
  induction l generalizing c with
  | nil =>
    simp only [show ∀ ds, dNone [] ds ↔ True from fun _ => by simp [dNone],and_true]
    exact dFactor_base _ _ _ _ p d x c flatS pos m
  | cons a l ih =>
    let e := dFlag a.1
    let f := fun i => e i :: c i
    have eq (ds) : dMono f ds ↔ dMono e ds ∧ dMono c ds := by
      constructor
      · intro h
        exact ⟨dMono_map f (fun v => v.headD false) _ h,dMono_map f List.tail _ h⟩
      · intro h
        exact dMono_map _ (fun v => v.1::v.2) _ ((dLocal_pair _ _ _ _ ds).mpr h)
    have ne (ds) : dNone (a::l) ds ↔ dNone l ds ∧ ¬ dMono e ds := by
      simp [dNone,e,and_comm]
    have hs : ∀ a ∈ l, a.1 ⊆ r := fun a ha => sub a (by simp [ha])
    have he (i) (hi : i∈s) : e i = false := by
      have nmem : i∉a.1 := fun k => d i hi (sub a (by simp) k)
      simp [e,dFlag,nmem]
    have hf (i) (hi : i∈s) (j) (hj : j∈s) : f i=f j := by simp [f,he i hi,he j hj,flatS i hi j hj]
    have cv (v : Block) (P : DShape → Prop) :
        dRefine b v x (fun ds => P ds ∧ dNone (a::l) ds) =
        dRefine b v x (fun ds => P ds ∧ dNone l ds) -
        dRefine b v x (fun ds => (P ds ∧ dNone l ds) ∧ dMono e ds) := by
      rw [← dRefine_sub _ _ _ _ (dMono e)]
      apply dRefine_congr
      intro ds _
      simp only [ne,and_assoc]
    rw [cv,cv,Int.sub_mul,ih c flatS hs]
    have g := ih f hf hs
    simp only [eq] at g
    congr 1
    refine Eq.trans ?_ (g.trans ?_)
    · apply dRefine_congr
      intro ds _
      simp only [and_assoc,and_left_comm,and_comm]
    · congr 1
      apply dRefine_congr
      intro ds _
      simp only [and_assoc,and_comm]
theorem dFactor (b : Times) (u r s : Block) (p : u.Perm (r++s)) (nd : u.Nodup) (x : DStarts n) (pos : ∀ i, 0 < b i) (m : (u.map b).sum ≤ 3*n) : dRefine b u x (fun ds => dMono (dFlag r) ds ∧ dConn r ds) = dRefine b r x (dConn r) * dRefine b s x (fun _ => True) := by
  obtain ⟨nr,_,dis⟩ := List.nodup_append.mp (p.nodup nd)
  have d : ∀ i ∈ s, i ∉ r := fun _ h k => dis _ k _ h rfl
  have sub (a) (ha : a ∈ dTests r) : a.1 ⊆ r :=
    fun _ h => (dCut_perm r a (List.mem_filter.mp ha).1).mem_iff.mpr (List.mem_append.mpr (.inl h))
  have g := dFactor_tests b u r s p d x (fun _ => []) (fun _ _ _ _ => rfl) pos m _ sub
  have ep (ds : DShape) : dMono (fun _ => ([] : List Bool)) ds := fun _ _ =>
    ⟨[],fun _ _ => rfl,fun _ _ => rfl⟩
  simp only [ep,and_true,true_and] at g
  refine Eq.trans ?_ (g.trans ?_)
  · apply dRefine_congr
    intro ds _
    exact ⟨fun ⟨a,h⟩ => ⟨a,(dTests_eq r ds nr a).mp h⟩,
      fun ⟨a,h⟩ => ⟨a,(dTests_eq r ds nr a).mpr h⟩⟩
  · congr 1
    apply dRefine_congr
    intro ds hd
    exact (dTests_eq _ _ nr (dMono_full _ _ hd)).symm
theorem dCut_eq (u : Block) (p : Block × Block) (c : Nat → Bool) (m : p ∈ cuts u) (t : ∀ i ∈ p.1, c i=true) (h : ∀ i ∈ p.2, c i=false) : p=(u.filter c,u.filter fun i => !c i) := by
  induction u generalizing p with
  | nil => simp [cuts] at m; simp [m]
  | cons a u ih =>
    simp only [cuts,List.mem_append,List.mem_map] at m
    rcases m with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
    · have eq := ih v hv (fun i hi => t i (by simp [hi])) h
      have ca := t a (by simp)
      simp [eq,ca]
    · have eq := ih v hv t (fun i hi => h i (by simp [hi]))
      have ca := h a (by simp)
      simp [eq,ca]
theorem dCuts_nd (u : Block) (nd : u.Nodup) : (cuts u).Nodup := by
  induction u with
  | nil => simp [cuts]
  | cons a u ih =>
    obtain ⟨ha,hu⟩ := List.nodup_cons.mp nd
    have h := ih hu
    rw [cuts,List.nodup_append]
    refine ⟨h.map _ ?_,h.map _ ?_,?_⟩
    · rintro ⟨x,y⟩ ⟨w,z⟩ h e
      simp at e
      exact h (Prod.ext e.1 e.2)
    · rintro ⟨x,y⟩ ⟨w,z⟩ h e
      simp at e
      exact h (Prod.ext e.1 e.2)
    · intro x hx y hy eq
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
      apply ha
      apply (dCut_perm u q hq).symm.subset
      have e : a::p.1=q.1 := congrArg Prod.fst eq
      simp [← e]
theorem dRoot_unique (a : Nat) (u : Block) (nd : (a::u).Nodup) (ds : DShape) (hd : ds ∈ dShapes (a::u).length (a::u) (a::u)) : ∃ p ∈ cuts u, (dMono (dFlag (a::p.1)) ds ∧ dConn (a::p.1) ds) ∧ ∀ q ∈ cuts u, (dMono (dFlag (a::q.1)) ds ∧ dConn (a::q.1) ds) → q=p := by
  classical
  let c := fun i => decide (∀ f : Nat → Bool, dMono f ds → f i=f a)
  have ca : c a=true := by simp [c]
  have mono : dMono c ds := by
    intro v hv
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ ((dShape_data _ _ _ _ hd).2.2 v hv).1
    have e (j) (h : j ∈ v.1 ∨ j ∈ v.2) : c j = c i := by
      have r (f : Nat → Bool) (m : dMono f ds) : f j=f i := by
        obtain ⟨z,t,u⟩ := m v hv
        exact (h.elim (t j) (u j)).trans (t i hi).symm
      unfold c
      congr 1
      apply propext
      exact ⟨fun q f m => (r f m).symm.trans (q f m), fun q f m => (r f m).trans (q f m)⟩
    exact ⟨c i,fun _ h => e _ (.inl h),fun _ h => e _ (.inr h)⟩
  let r := a::u.filter c
  have er (i) (hi : i∈a::u) : c i = dFlag r i := by
    rcases List.mem_cons.mp hi with rfl|h
    · simp [dFlag,r,ca]
    · have e : i≠a := by rintro rfl; exact (List.nodup_cons.mp nd).1 h
      simp [dFlag,r,h,e]
  refine ⟨_,dCut_filter u c,⟨dMono_eq _ _ _ _ hd er mono,?_⟩,?_⟩
  · intro f m i hi j hj
    have w (k) (hk : k∈r) : f k=f a := by
      have e : c k=true := (List.mem_cons.mp hk).elim (fun h => h ▸ ca)
        (fun h => (List.mem_filter.mp h).2)
      exact of_decide_eq_true e f m
    exact (w _ hi).trans (w _ hj).symm
  · rintro q hq ⟨m,b⟩
    apply dCut_eq u q c hq
    · intro i hi
      exact (b c mono i (by simp [hi]) a (by simp)).trans ca
    · intro i hi
      have ne : i≠a := by
        rintro rfl
        exact (List.nodup_cons.mp nd).1 ((dCut_perm _ _ hq).symm.subset (List.mem_append.mpr (.inr hi)))
      have nw := dCut_disjoint _ _ hq (List.nodup_cons.mp nd).2 i hi
      have bad : ¬∀ f : Nat → Bool, dMono f ds → f i=f a := by
        intro z
        have := z _ m
        simp [dFlag,ne,nw] at this
      simp [c,bad]
theorem dTot_one {β : Type} (l : List β) (nd : l.Nodup) (p : β → Prop) (a : β) (ha : a ∈ l) (pa : p a) (u : ∀ i ∈ l, p i → i=a) (f : β → Int) (w : Int) (h : ∀ i ∈ l, p i → f i=w) (z : ∀ i ∈ l, ¬p i → f i=0) : tot l f = w := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    obtain ⟨nb,db⟩ := List.nodup_cons.mp nd
    rw [tc]
    by_cases q : p b
    · have e := u b (by simp) q
      subst b
      rw [h a (by simp) q, dTot_zero l f,Int.add_zero]
      intro i hi
      apply z i (by simp [hi])
      intro pi
      exact nb ((u i (by simp [hi]) pi) ▸ hi)
    · have ne : a≠b := by rintro rfl; contradiction
      rw [z b (by simp) q,Int.zero_add]
      exact ih db ((List.mem_cons.mp ha).resolve_left ne) (fun i hi => u i (by simp [hi]))
        (fun i hi => h i (by simp [hi])) (fun i hi => z i (by simp [hi]))
theorem dTot_swap {A B : Type} (l : List A) (r : List B) (f : A → B → Int) : tot l (fun i => tot r (f i)) = tot r (fun j => tot l (fun i => f i j)) := by
  induction l with
  | nil => simp only [tn]; exact (dTot_zero _ _ (fun _ _ => rfl)).symm
  | cons a l ih => simp only [tc,dTot_add,ih]
theorem dRefine_split (b : Times) (a : Nat) (u : Block) (nd : (a::u).Nodup) (x : DStarts n) (pos : ∀ i, 0 < b i) (m : ((a::u).map b).sum ≤ 3*n) : dRefine b (a::u) x (fun _ => True) = tot (cuts u) (fun p => dRefine b (a::p.1) x (dConn (a::p.1)) * dRefine b p.2 x (fun _ => True)) := by
  classical
  let P := fun (p : Block × Block) ds => dMono (dFlag (a::p.1)) ds ∧ dConn (a::p.1) ds
  have e : dRefine b (a::u) x (fun _ => True) =
      tot (cuts u) (fun p => dRefine b (a::u) x (P p)) := by
    unfold dRefine
    refine Eq.trans ?_ (dTot_swap (cuts u) (dShapes (a::u).length (a::u) (a::u)) (fun p d => @ite Int (P p d) (Classical.propDecidable _) (dTerm x (dEnd b x) d) 0)).symm
    apply dTot_congr
    intro ds hd
    obtain ⟨p,hp,pp,hq⟩ := dRoot_unique a u nd ds hd
    symm
    exact dTot_one _ (dCuts_nd u (List.nodup_cons.mp nd).2) (fun q => P q ds)
      p hp pp hq _ _ (fun i _ hi => by simp [hi]) (fun i _ hi => by simp [hi])
  rw [e]
  apply dTot_congr
  intro p hp
  exact dFactor b _ _ _ ((dCut_perm u p hp).cons a) nd x pos m
def dDepends (u : Block) (f : DStarts n → Int) :=
  ∀ x y, (∀ i ∈ u, x i=y i) → f x=f y
theorem dRefine_dep (b : Times) (u : Block) (P : DShape → Prop) : dDepends (n:=n) u (fun x => dRefine b u x P) := by
  intro x y h
  apply dTot_congr
  intro ds hd
  have e : dLocal x (dEnd b x) ds ↔ dLocal y (dEnd b y) ds := by
    have aux (f g : DStarts n) (q : ∀ i∈u, f i=g i) (m : dLocal f (dEnd b f) ds) :
        dLocal g (dEnd b g) ds := by
      intro v hv
      obtain ⟨t,r⟩ := dShape_support _ _ hd v hv
      obtain ⟨z,ht,hh⟩ := m v hv
      exact ⟨z,fun i hi => (q i (t hi)).symm.trans (ht i hi),
        fun i hi => by rw [dEnd,← q i (r hi)]; exact hh i hi⟩
    exact ⟨aux _ _ h,aux _ _ (fun i hi => (h i hi).symm)⟩
  by_cases t : dLocal x (dEnd b x) ds
  · simp only [dTerm,t,e.mp t,ite_true]
  · simp only [dTerm,t,mt e.mpr t,ite_false]
theorem dFree_perm (u v : Block) (p : u.Perm v) (f : DStarts n → Int) : dFree n u f = dFree n v f := by
  induction p generalizing f with
  | nil => rfl
  | cons a p ih => simp only [dFree,ih]
  | trans p q i j => rw [i,j]
  | swap a b l =>
    by_cases e : a=b
    · simp [e]
    have he (p q : Fin n) (x : DStarts n) :
        dUpd b p (dUpd a q x)=dUpd a q (dUpd b p x) := by
      funext i
      unfold dUpd
      split <;> split <;> first | rfl | subst i; exact (e (Eq.symm (by assumption))).elim
    simp only [dFree,he]
    exact sum_swap _
theorem dFree_pair (u v : Block) (d : ∀ i ∈ v, i ∉ u) (f g : DStarts n → Int) (hf : dDepends u f) (hg : dDepends v g) : dFree n (u++v) (fun x => f x*g x) = dFree n u f * dFree n v g := by
  induction u generalizing f with
  | nil =>
    rw [List.nil_append,dFree,← dFree_mul]
    congr 1
    funext x
    rw [hf x (fun _ => 0) (by simp)]
  | cons a u ih =>
    have ds : ∀ i∈v, i∉u := fun i hi h => d i hi (by simp [h])
    have upd (p : Fin n) (x) : g (dUpd a p x) = g x := by
      apply hg
      intro i hi
      have ne : i ≠ a := fun e => d i hi (by simp [e])
      simp [dUpd,ne]
    have sub (p : Fin n) : dDepends u (fun x => f (dUpd a p x)) := by
      intro x y eq
      apply hf
      intro i hi
      simp only [dUpd]
      split
      · rfl
      · rename_i e
        exact eq i ((List.mem_cons.mp hi).resolve_left e)
    simp only [List.cons_append,dFree,upd,fun p => ih ds _ (sub p)]
    rw [Int.mul_comm,← smul]
    congr 1
    funext p
    rw [Int.mul_comm]
noncomputable def dAll (n : Nat) [NeZero n] (b : Times) (u : Block) :=
  dFree n u (fun x => dRefine b u x (fun _ => True))
noncomputable def dJoined (n : Nat) [NeZero n] (b : Times) (u : Block) :=
  dFree n u (fun x => dRefine b u x (dConn u))
theorem dComponent_product (b : Times) (a : Nat) (u : Block) (nd : (a::u).Nodup) (pos : ∀ i, 0 < b i) (m : ((a::u).map b).sum ≤ 3*n) : dAll n b (a::u) = tot (cuts u) fun p => dJoined n b (a::p.1) * dAll n b p.2 := by
  unfold dAll dJoined
  simp only [fun x => dRefine_split b a u nd x pos m]
  rw [dFree_tot (n:=n) (a::u) (cuts u) (fun x p => dRefine b (a::p.1) x (dConn (a::p.1)) *
    dRefine b p.2 x (fun _ => True))]
  apply dTot_congr
  intro p hp
  have perm : (a::u).Perm ((a::p.1)++p.2) := (dCut_perm u p hp).cons a
  have dis := (List.nodup_append.mp (perm.nodup nd)).2.2
  rw [dFree_perm _ _ perm]
  exact dFree_pair _ _ (fun i hi h => dis _ h _ hi rfl) _ _ (dRefine_dep _ _ _) (dRefine_dep _ _ _)
def dOK (n : Nat) [NeZero n] (b : Times) (ds : DShape) :=
  ∃ x : DStarts n, dLocal x (dEnd b x) ds
open scoped Classical in
noncomputable def dH (n : Nat) [NeZero n] (b : Times) (u : Block) :=
  tot (dShapes u.length u u) fun ds =>
    if dConn u ds ∧ dOK n b ds then dProd ds else 0
theorem dRigid (b : Times) (u : Block) (ds : DShape) (k : dConn u ds) (x y : DStarts n) (p : dLocal x (dEnd b x) ds) (q : dLocal y (dEnd b y) ds) (a : Nat) (m : a∈u) (e : x a=y a) : ∀ i ∈ u, x i=y i := by
  let c := fun i => decide (x i=y i)
  have r : dMono c ds := by
    intro v hv
    obtain ⟨t,p1,p2⟩ := p v hv
    obtain ⟨h,q1,q2⟩ := q v hv
    refine ⟨decide (t=h),fun i hi => by simp [c,p1 i hi,q1 i hi],?_⟩
    intro i hi
    have w : x i=y i ↔ t=h := by
      rw [← p2 i hi,← q2 i hi,dEnd,dEnd,move,cancel]
    simp [c,w]
  intro i hi
  have h := k _ r i hi a m
  simpa [c,e] using h
theorem dShift (b : Times) (ds : DShape) (ok : dOK n b ds) (a : Nat) (p : Fin n) : ∃ x : DStarts n, dLocal x (dEnd b x) ds ∧ x a=p := by
  obtain ⟨x,h⟩ := ok
  let z := p + inv (x a)
  refine ⟨fun i => z+x i,?_,by simp [z]⟩
  intro v hv
  obtain ⟨w,t,r⟩ := h v hv
  exact ⟨z+w,fun i hi => congrArg (z+·) (t i hi),fun i hi => by simp only [dEnd,assoc,← r i hi]⟩
open scoped Classical in
theorem dFree_pick (u : Block) (nd : u.Nodup) (x : DStarts n) :
    dFree n u (fun y => if ∀ i∈u, y i=x i then 1 else 0) = 1 := by
  induction u with
  | nil => simp [dFree]
  | cons a u ih =>
    obtain ⟨ha,hu⟩ := List.nodup_cons.mp nd
    have e (p : Fin n) (y : DStarts n) :
        (∀ i∈a::u, dUpd a p y i=x i) ↔ p=x a ∧ ∀ i∈u, y i=x i := by
      have z (i) (m : i∈u) : i≠a := by rintro rfl; contradiction
      simp [dUpd]
      intro _
      exact ⟨fun g i hi => by simpa [z i hi] using g i hi,fun g i hi => by simp [z i hi,g i hi]⟩
    have step (p : Fin n) :
        dFree n u (fun y => if ∀ i∈a::u, dUpd a p y i=x i then 1 else 0) =
        hit p (x a)*1 := by
      by_cases q : p=x a
      · simp only [e,q,true_and,hit,ite_true,Int.one_mul]
        exact ih hu
      · simp only [e,q,false_and,ite_false,hit,dFree_zero,Int.zero_mul]
    rw [dFree]
    simp only [step]
    exact pick _ (fun _ => 1)
theorem dConnected_assignments (b : Times) (a : Nat) (u : Block) (nd : (a::u).Nodup) (ds : DShape) (hd : ds ∈ dShapes (a::u).length (a::u) (a::u)) (k : dConn (a::u) ds) (ok : dOK n b ds) : dAssignments n b (a::u) ds = n := by
  classical
  obtain ⟨ha,hu⟩ := List.nodup_cons.mp nd
  rw [dAssignments,dFree]
  suffices ∀ p : Fin n, dFree n u (fun y => if dLocal (dUpd a p y)
      (dEnd b (dUpd a p y)) ds then 1 else 0) = 1 by
    simp only [this,scon,Int.mul_one]
  intro p
  obtain ⟨x,hx,px⟩ := dShift b ds ok a p
  refine Eq.trans ?_ (dFree_pick u hu x)
  congr 1
  funext y
  have e : dLocal (dUpd a p y) (dEnd b (dUpd a p y)) ds ↔ ∀ i ∈ u, y i=x i := by
    constructor
    · intro h i hi
      have q := dRigid b _ ds k _ _ h hx a (by simp) (by simp [dUpd,px]) i (by simp [hi])
      have ne : i≠a := by rintro rfl; contradiction
      simpa [dUpd,ne] using q
    · intro h v hv
      have q (i) (hi : i∈a::u) : dUpd a p y i=x i := by
        rw [dUpd]
        split
        · rename_i e; simp [e,px]
        · rename_i e; exact h _ ((List.mem_cons.mp hi).resolve_left e)
      obtain ⟨r,s⟩ := dShape_support _ _ hd v hv
      obtain ⟨z,t,w⟩ := hx _ hv
      exact ⟨z,fun i hi => (q i (r hi)).trans (t i hi),
        fun i hi => by rw [dEnd,q i (s hi)]; exact w i hi⟩
  simp only [e]
theorem dJoined_H (b : Times) (a : Nat) (u : Block) (nd : (a::u).Nodup) : dJoined n b (a::u) = (n:Int) * dH n b (a::u) := by
  classical
  unfold dJoined dRefine dH
  rw [← dTot_mul]
  let f := fun (x : DStarts n) (d : DShape) =>
    @ite Int (dConn (a::u) d) (Classical.propDecidable _) (dTerm x (dEnd b x) d) 0
  rw [dFree_tot _ _ f]
  apply dTot_congr
  intro ds hd
  by_cases hk : dConn (a::u) ds
  · by_cases ok : dOK n b ds
    · have z := dConnected_assignments b a u nd ds hd hk ok
      rw [← z]
      simp only [f,hk,ok,and_self,ite_true]
      rw [Int.mul_comm,dAssignments,← dFree_mul]
      congr 1
      funext x
      simp [dTerm]
      split <;> simp
    · have q (x : DStarts n) : ¬dLocal x (dEnd b x) ds := fun e => ok ⟨x,e⟩
      simp only [f,hk,ok,true_and,ite_false,ite_true,dTerm,q,dFree_zero,Int.mul_zero]
  · simp only [f,hk,false_and,ite_false,dFree_zero,Int.mul_zero]
theorem dAll_bal (b : Times) (u : Block) (nd : u.Nodup) (pos : ∀ i, 0 < b i) (mass3 : (u.map b).sum ≤ 3*n) : dAll n b u = Bal (u.map fun i => Fin.ofNat n (b i)) (fun _ => 0) := by
  classical
  rw [dBal_free _ _ nd]
  unfold dAll dRefine
  congr 1
  funext x
  simp only [ite_true,Int.zero_add,dFlux_zero]
  split
  · rename_i h
    exact dRefinements_one _ _ _ _ _ (Nat.le_refl _) h (dFlux_cap _ _ _ pos mass3 h)
  · rename_i h
    exact dRefinements_zero _ _ _ _ _ h
theorem dSum_mod (b : Times) (u : Block) (x : DStarts n) (bal : ∀ z, dCount x u z=dCount (dEnd b x) u z) : n ∣ (u.map b).sum := by
  have p : (u.map x).Perm (u.map (dEnd b x)) := List.perm_iff_count.mpr bal
  have eq : (u.map fun i => (x i).val).sum = (u.map fun i => (dEnd b x i).val).sum := by
    simpa only [List.map_map,Function.comp_def] using (p.map Fin.val).sum_nat
  have aux (l : Block) :
      ((l.map fun i => (x i).val).sum + (l.map b).sum)%n =
        (l.map fun i => (dEnd b x i).val).sum%n := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have h : (dEnd b x a).val = ((x a).val + b a)%n := by
        simp only [dEnd,Fin.val_add,Fin.val_ofNat,Nat.add_mod_mod]
      simp only [List.map_cons,List.sum_cons,h]
      rw [show ∀ p q r s : Nat, (p+q)+(r+s)=(p+r)+(q+s) by intros; omega,
        Nat.add_mod,ih,Nat.add_mod_mod]
  have he : Fin.ofNat n (u.map b).sum + Fin.ofNat n (u.map fun i => (x i).val).sum =
      Fin.ofNat n (u.map fun i => (x i).val).sum := by
    rw [mod_addD,Nat.add_comm]
    exact Fin.ext ((aux u).trans (congrArg (fun v => v%n) eq.symm))
  have e := ((move _ _ _).mp he).trans (ai _)
  exact Nat.dvd_iff_mod_eq_zero.mpr (congrArg Fin.val e)
theorem dH_zero (b : Times) (u : Block) (bad : ¬n ∣ (u.map b).sum) : dH n b u=0 := by
  apply dTot_zero
  intro ds hd
  split
  · rename_i h
    obtain ⟨x,hx⟩ := h.2
    exact (bad (dSum_mod b u x (dLocal_balanced _ _ _ _ _ _ hd hx))).elim
  · rfl
theorem dAll_zero (b : Times) (u : Block) (bad : ¬n ∣ (u.map b).sum) : dAll n b u=0 := by
  unfold dAll
  have h (x : DStarts n) : dRefine b u x (fun _ => True) = 0 := by
    unfold dRefine
    simp only [ite_true]
    exact dRefinements_zero _ _ _ _ _ (fun e => bad (dSum_mod b u x e))
  simp only [h,dFree_zero]
def dRemove : Block → (Nat → Block → Int) → Int
  | [], _ => 0
  | a::u, f => f a u + dRemove u (fun b s => f b (a::s))
omit [NeZero n] in
theorem dRemove_sum (u : Block) (f : Fin n → Nat → Block → Int) : S (fun x => dRemove u (f x)) = dRemove u (fun b s => S (fun x => f x b s)) := by
  induction u generalizing f with
  | nil => simp [dRemove,scon]
  | cons a u ih =>
    rw [dRemove]
    simp only [dRemove,sadd]
    rw [ih (fun x b s => f x b (a::s))]
theorem dBal_remove (u : Block) (f : Profile n) : f 0 * Bal (u.map (Fin.ofNat n)) f = dRemove u (fun b s => diffB (s.map (Fin.ofNat n)) f (Fin.ofNat n b)) := by
  induction u generalizing f with
  | nil =>
    simp only [List.map_nil,bal_nil,dRemove]
    split
    · rename_i h; simp [h]
    · simp
  | cons a u ih =>
    rw [List.map_cons,bal_strip,dRemove]
    simp only [ih]
    rw [dRemove_sum u (fun x b s => diffB (s.map (Fin.ofNat n))
      (stepD f (Fin.ofNat n a) x) (Fin.ofNat n b))]
    simp only [diff_sum,List.map_cons]
theorem dRemove_const (u : Block) (f : Nat → Block → Int) (c : Int) (h : ∀ b s, u.Perm (b::s) → f b s=c) : dRemove u f = u.length * c := by
  induction u generalizing f with
  | nil => simp [dRemove]
  | cons a u ih =>
    rw [dRemove,h a u (.refl _),ih,List.length_cons,Int.natCast_add,Int.natCast_one,
      Int.add_mul,Int.one_mul,Int.add_comm]
    intro b s p
    exact h _ _ ((p.cons a).trans (.swap _ _ _))
theorem dBad_tile (u : Block) (f : Profile n) (m : S f + u.sum = (n:Int)) (hi : 2 ≤ f 0) : Bal (u.map (Fin.ofNat n)) (D f) = 0 := by
  induction u generalizing f with
  | nil =>
    rw [List.map_nil,bal_nil]
    split
    · rename_i h
      have e : f = fun _ => f 0 := by
        funext z
        simpa using flat _ h 0 z
      rw [e,scon] at m
      have hn : 0 < (n:Int) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
      have q := Int.mul_lt_mul_of_pos_left (show 1 < f 0 by omega) hn
      simp at m q
      omega
    · rfl
  | cons a u ih =>
    have e (x : Fin n) :
        Bal (u.map (Fin.ofNat n)) (stepD (D f) (Fin.ofNat n a) x) = 0 := by
      have p : stepD (D f) (Fin.ofNat n a) x = D (fun i => f i + arc x a i) := by
        funext i
        have := darc x a i
        simp only [stepD,D] at *
        omega
      rw [p]
      apply ih
      · rw [sadd,mass]
        simp at m
        omega
      · have q : 0 ≤ arc x a 0 := by
          clear ih m p
          induction a with
          | zero => exact Int.le_refl 0
          | succ a k => rw [arc]; apply Int.add_nonneg k; unfold hit; split <;> omega
        omega
    simp only [List.map_cons,Bal,e,scon,Int.mul_zero]
theorem dSimple_count (u : Block) (a : Nat) (ha : 0<a) (m : a + u.sum = n) (pos : ∀ i∈u, 0<i) : Bal (u.map (Fin.ofNat n)) (dif 0 (Fin.ofNat n a)) = factorial u.length := by
  suffices ∀ k (u : Block) (a : Nat), u.length=k → 0<a → a+u.sum=n →
      (∀ i∈u, 0<i) → Bal (u.map (Fin.ofNat n)) (dif 0 (Fin.ofNat n a)) =
        factorial k from this _ u a rfl ha m pos
  clear ha m pos a u
  intro k
  induction k with
  | zero =>
    intro u a lk _ m _
    have h := List.length_eq_zero_iff.mp lk
    subst u
    simp at m
    have e : Fin.ofNat n a = 0 := by rw [m]; exact Fin.ext (Nat.mod_self _)
    simp [bal_nil,e,dif,factorial]
  | succ k ih =>
    intro u a lk ha m pos
    have lt : a<n := by
      cases u with
      | nil => simp at lk
      | cons b v =>
        have h := pos b (by simp)
        rw [List.sum_cons] at m
        omega
    have h := dBal_remove u (dif 0 (Fin.ofNat n a))
    rw [dif_at (nzD ⟨ha,lt⟩),Int.one_mul] at h
    rw [h,dRemove_const _ _ (factorial k),factorial,lk,Int.natCast_mul]
    intro b s p
    have hb := pos b (p.mem_iff.mpr (by simp))
    have l := p.length_eq
    rw [List.length_cons] at l
    rw [p.sum_nat,List.sum_cons] at m
    have dz : Bal (s.map (Fin.ofNat n))
        (stepD (dif 0 (Fin.ofNat n a)) (Fin.ofNat n b) 0) = 0 := by
      have e : stepD (dif 0 (Fin.ofNat n a)) (Fin.ofNat n b) 0 =
          D (fun i => arc 0 a i + arc (0 : Fin n) b i) := by
        funext i
        have x := darc (0 : Fin n) a i
        have y := darc (0 : Fin n) b i
        simp only [Fin.zero_add,D,stepD,dif] at *
        omega
      rw [e]
      apply dBad_tile
      · rw [sadd,mass,mass]; omega
      · have x := visits_at_least (0 : Fin n) 0 a ha
        have y := visits_at_least (0 : Fin n) 0 b hb
        simp only [hit,ite_true] at x y
        omega
    rw [diffB,bal_in,dz,Int.sub_zero,mod_addD]
    exact ih s (a+b) (by omega) (by omega) (by omega)
      (fun i hi => pos i (p.mem_iff.mpr (by simp [hi])))
def dC (u : Block) : Int := factorial (u.length-1)
theorem dAll_n (b : Times) (u : Block) (nd : u.Nodup) (pos : ∀ i, 0 < b i) (m : (u.map b).sum=n) : dAll n b u = (n:Int) * dC u := by
  rw [dAll_bal b u nd pos (by omega)]
  cases u with
  | nil => simp at m; exact (NeZero.ne n m.symm).elim
  | cons a u =>
    have e : (fun _ : Fin n => (0:Int)) = dif 0 0 := by funext i; simp [dif]
    change Bal ((a::u).map (Fin.ofNat n ∘ b)) _ = _
    rw [e,← List.map_map (g:=Fin.ofNat n) (f:=b),List.map_cons,List.map_cons,bal_flat,
      dSimple_count _ _ (pos a)]
    · simp [dC]
    · simpa using m
    · intro i hi
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      exact pos j
theorem dMass_pos (b : Times) (u : Block) (pos : ∀ i, 0<b i) (ne : u≠[]) : 0 < (u.map b).sum := by
  cases u with
  | nil => contradiction
  | cons i u => simp only [List.map_cons,List.sum_cons]; have := pos i; omega
theorem dAll_main (b : Times) (a : Nat) (u : Block) (nd : (a::u).Nodup)
    (pos : ∀ i, 0 < b i) (m : ((a::u).map b).sum ≤ 3*n) :
    dAll n b (a::u) = (n:Int)*dH n b (a::u) +
      tot (cuts u) fun p => if p.2=[] then 0 else
        (n:Int)*dH n b (a::p.1)*dAll n b p.2 := by
  rw [dComponent_product b a u nd pos m]
  have yes : u.filter (fun _ => true) = u := List.filter_eq_self.mpr (fun _ _ => rfl)
  have no : u.filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
  have em : (u,([]:Block))∈cuts u := by
    simpa [yes,no] using dCut_filter u (fun _ => true)
  have unique (p) (hp : p∈cuts u) (e : p.2=[]) : p=(u,[]) := by
    simpa [yes,no] using dCut_eq u p (fun _ => true) hp (fun _ _ => rfl) (by simp [e])
  have val : tot (cuts u) (fun p => if p.2=[] then (n:Int)*dH n b (a::u) else 0)
      = (n:Int)*dH n b (a::u) := by
    exact dTot_one _ (dCuts_nd u (List.nodup_cons.mp nd).2) (fun p => p.2=[])
      _ em rfl unique _ _ (fun _ _ h => by simp [h]) (fun _ _ h => by simp [h])
  refine Eq.trans ?_ (congrArg (· + _) val)
  rw [← dTot_add]
  apply dTot_congr
  intro p hp
  have pp : (a::u).Perm ((a::p.1)++p.2) := (dCut_perm u p hp).cons a
  have nr := (List.nodup_append.mp (pp.nodup nd)).1
  rw [dJoined_H b a _ nr]
  by_cases e : p.2=[]
  · rw [unique p hp e]
    simp [dAll,dFree,dRefine,dShapes,dTerm,dProd,dLocal]
  · simp [e]
omit [NeZero n] in
theorem dProper_n (b : Times) (r s : Block) (pos : ∀ i, 0<b i) (hr : r≠[]) (hs : s≠[]) (lt : (r.map b).sum+(s.map b).sum≤3*n) (div : n ∣ (r.map b).sum) : (r.map b).sum=n ∨ (r.map b).sum=2*n := by
  have a := dMass_pos b r pos hr
  have c := dMass_pos b s pos hs
  obtain ⟨k,h⟩ := div
  have bound : k<3 := by
    by_cases h' : 3≤k
    case neg => omega
    have g := Nat.mul_le_mul_left n h'
    rw [Nat.mul_comm n 3] at g
    omega
  have k' : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases k' with rfl|rfl|rfl <;> simp [Nat.mul_comm] at * <;> omega
theorem dH_n (b : Times) (u : Block) (nd : u.Nodup) (pos : ∀ i, 0<b i) (m : (u.map b).sum=n) : dH n b u = dC u := by
  have h := dAll_n b u nd pos m
  cases u with
  | nil => simp at m; exact (NeZero.ne n m.symm).elim
  | cons a u =>
    rw [dAll_main b a u nd pos (by omega),dTot_zero,Int.add_zero] at h
    · exact Int.eq_of_mul_eq_mul_left (by exact_mod_cast NeZero.ne n) h
    intro p hp
    split
    · rfl
    · rename_i ne
      have w := dMass_cut b (a::u) (a::p.1) p.2 ((dCut_perm u p hp).cons a)
      have ht := dMass_pos b p.2 pos ne
      have bad : ¬ n ∣ ((a::p.1).map b).sum := by
        intro d
        have := dProper_n b (a::p.1) p.2 pos (by simp) ne (by omega) d
        omega
      simp [dH_zero _ _ bad]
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
    tot (l.filter q) f = tot l (fun i => if q i then f i else 0) := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : q a <;> simp [h,ih]
theorem dPairC_eq (n : Nat) (b : Times) (a : Nat) (u : Block) :
    dPairC n b (a::u) = tot (cuts u) fun p =>
      if ((a::p.1).map b).sum=n ∧ (p.2.map b).sum=n then dC (a::p.1) * dC p.2 else 0 := by
  simp only [dPairC,dPairs,dFirst,dTot_filter,Bool.and_eq_true,beq_iff_eq]
  simp only [tot,List.map_map,Function.comp_def]
theorem dQuad_eq (n : Nat) (b : Times) (a : Nat) (u : Block) :
    dQuad n b (a::u) = tot (cuts u) fun p =>
      if ((a::p.1).map b).sum=n then dC (a::p.1) * dPairC n b p.2 else 0 := by
  unfold dQuad dTriples
  rw [dTot_flat,dFirst]
  have mp {A B : Type} (l : List A) (g : A → B) (f : B → Int) :
      tot (l.map g) f = tot l (fun i => f (g i)) := by simp [tot,Function.comp_def]
  rw [mp]
  apply dTot_congr
  intro p _
  split
  · rw [mp,dPairC,← dTot_mul]
  · rfl
theorem dAll_two (b : Times) (u : Block) (nd : u.Nodup) (pos : ∀ i, 0<b i) (m : (u.map b).sum=2*n) : dAll n b u = (n:Int)*dH n b u + (n:Int)^2*dPairC n b u := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  cases u with
  | nil => simp at m; omega
  | cons a u =>
    rw [dAll_main b a u nd pos (by omega),dPairC_eq,← dTot_mul]
    congr 1
    apply dTot_congr
    intro p hp
    have pp : (a::u).Perm ((a::p.1)++p.2) := (dCut_perm u p hp).cons a
    obtain ⟨nr,ns,_⟩ := List.nodup_append.mp (pp.nodup nd)
    have w := dMass_cut b _ _ _ pp
    by_cases e : p.2=[]
    · simp [e,Ne.symm (NeZero.ne n)]
    have hs := dMass_pos b p.2 pos e
    by_cases d : n ∣ ((a::p.1).map b).sum
    · have q := dProper_n b (a::p.1) p.2 pos (by simp) e (by omega) d
      have hr : ((a::p.1).map b).sum=n := by omega
      have ht : (p.2.map b).sum=n := by omega
      simp only [e,ite_false,hr,ht,and_self,ite_true,dH_n b _ nr pos hr,dAll_n b _ ns pos ht,
        Int.pow_succ,Int.pow_zero,Int.one_mul]
      ac_rfl
    · have bad : ((a::p.1).map b).sum≠n := fun h => d (h.symm ▸ Nat.dvd_refl _)
      simp only [e,bad,ite_false,false_and,dH_zero b _ d,Int.mul_zero,Int.zero_mul]
theorem dAll_three (b : Times) (u : Block) (nd : u.Nodup) (pos : ∀ i, 0<b i) (m : (u.map b).sum=3*n) : dAll n b u = (n:Int)*(dH n b u + (n:Int)*dLinear n b u + (n:Int)^2*dQuad n b u) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  cases u with
  | nil => simp at m; omega
  | cons a u =>
    have lin : dLinear n b (a::u) = tot (cuts u) fun p =>
        if ((a::p.1).map b).sum=n then dC (a::p.1)*dH n b p.2 else
        if (p.2.map b).sum=n then dC p.2*dH n b (a::p.1) else 0 := by
      simp only [dLinear,dFirst,tot,List.map_map,Function.comp_def]
    rw [dAll_main b a u nd pos (by omega),lin,dQuad_eq,Int.add_assoc,Int.mul_add,
      ← dTot_mul,← dTot_mul,← dTot_add,← dTot_mul]
    congr 1
    apply dTot_congr
    intro p hp
    have pp : (a::u).Perm ((a::p.1)++p.2) := (dCut_perm u p hp).cons a
    obtain ⟨nr,ns,_⟩ := List.nodup_append.mp (pp.nodup nd)
    have w := dMass_cut b _ _ _ pp
    by_cases e : p.2=[]
    · have z : (p.2.map b).sum=0 := by simp [e]
      have h1 : ((a::p.1).map b).sum≠n := by omega
      have h2 : (p.2.map b).sum≠n := by omega
      simp only [e,h1,ite_true,ite_false,Int.mul_zero,Int.add_zero]
      simp [Ne.symm (NeZero.ne n)]
    have hs := dMass_pos b p.2 pos e
    by_cases d : n ∣ ((a::p.1).map b).sum
    · rcases dProper_n b (a::p.1) p.2 pos (by simp) e (by omega) d with h|h
      · have t : (p.2.map b).sum=2*n := by omega
        simp only [e,ite_false,h,ite_true,dH_n b _ nr pos h,dAll_two b _ ns pos t,Int.mul_add]
        congr 1 <;> ac_rfl
      · have t : (p.2.map b).sum=n := by omega
        have h' : ((a::p.1).map b).sum≠n := by omega
        simp only [e,h',ite_false,t,ite_true,dAll_n b _ ns pos t,Int.mul_zero,Int.add_zero]
        ac_rfl
    · have h1 : ((a::p.1).map b).sum≠n := by intro h; apply d; rw [h]; exact Nat.dvd_refl _
      have h2 : (p.2.map b).sum≠n := by
        intro h
        apply d
        exact ⟨2,by omega⟩
      simp only [e,h1,h2,ite_false,dH_zero b _ d,Int.mul_zero,Int.zero_mul,Int.add_zero]
theorem dQuadratic_formula (b : Times) (u : Block) (nd : u.Nodup) (pos : ∀ i, 0 < b i) (as : List Nat) (a : Nat) (m : a + as.sum = 2*n+1) (labels : u.map b = (a::as) ++ [n-1]) : placements as (arc (0 : Fin n) a) = dH n b u + (n:Int)*dLinear n b u + (n:Int)^2*dQuad n b u := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have mass3 : (u.map b).sum = 3*n := by
    rw [labels,List.sum_append,List.sum_cons,List.sum_singleton]
    omega
  apply Int.eq_of_mul_eq_mul_left (show (n:Int)≠0 by omega)
  rw [← dAll_three b u nd pos mass3,dAll_bal b u nd pos (by omega),
    ← dUnanchor as a m,← labels,List.map_map]
  rfl
theorem dC_pos (u : Block) : 0 < dC u := by
  have h (k : Nat) : 0 < factorial k := by
    induction k with
    | zero => exact Nat.zero_lt_one
    | succ k ih => exact Nat.mul_pos (Nat.succ_pos _) ih
  unfold dC
  exact_mod_cast h (u.length-1)
theorem dQuad_positive (n : Nat) (b : Times) (u : Block) : 0 < dQuad n b u ↔ dTriples n b u ≠ [] := by
  unfold dQuad
  generalize dTriples n b u = l
  induction l with
  | nil => simp
  | cons a l ih =>
    have h := Int.mul_pos (dC_pos a.1) (Int.mul_pos (dC_pos a.2.1) (dC_pos a.2.2))
    rw [tc]
    by_cases e : l=[]
    · simp [e,h]
    · have := ih.mpr e
      exact iff_of_true (by omega) (by simp)
abbrev DVert (ds : DShape) := {v // v∈ds}
abbrev DEdge (u : Block) := {i // i∈u}
def dInc (ds : DShape) (sel : DVtx → Block) (f : Nat → DVert ds) :=
  ∀ v : DVert ds, ∀ i ∈ sel v.val, f i=v
theorem dInc_unique (ds : DShape) (sel : DVtx → Block) (nd : (ds.flatMap sel).Nodup) (v w : DVtx) (hv : v∈ds) (hw : w∈ds) (i : Nat) (hi : i∈sel v) (hj : i∈sel w) : v=w := by
  induction ds with
  | nil => simp at hv
  | cons a ds ih =>
    rw [List.flatMap_cons] at nd
    obtain ⟨_,n,d⟩ := List.nodup_append.mp nd
    rcases List.mem_cons.mp hv with rfl|m <;> rcases List.mem_cons.mp hw with rfl|k
    · rfl
    · exact (d i hi i (List.mem_flatMap.mpr ⟨_,k,hj⟩) rfl).elim
    · exact (d i hj i (List.mem_flatMap.mpr ⟨_,m,hi⟩) rfl).elim
    · exact ih n m k
theorem dInc_exists (ds : DShape) (sel : DVtx → Block) (u : Block) (p : u.Perm (ds.flatMap sel)) (nd : u.Nodup) (ne : u≠[]) : ∃ f : Nat → DVert ds, dInc ds sel f ∧ ∀ i∈u, i ∈ sel (f i).val := by
  classical
  have get (i) (h : i∈u) : ∃ v : DVert ds, i∈sel v.val := by
    obtain ⟨v,hv,hi⟩ := List.mem_flatMap.mp (p.mem_iff.mp h)
    exact ⟨⟨v,hv⟩,hi⟩
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ ne
  let f (i : Nat) := if h : i∈u then Classical.choose (get i h) else Classical.choose (get a ha)
  have ok (i) (h : i∈u) : i∈sel (f i).val := by
    simp only [f,h,dite_eq_left]
    exact Classical.choose_spec (get i h)
  refine ⟨f,?_,ok⟩
  intro v i hi
  have h : i∈u := p.mem_iff.mpr (List.mem_flatMap.mpr ⟨_,v.property,hi⟩)
  exact Subtype.ext (dInc_unique ds sel (p.nodup nd) _ _ (f i).property v.property i (ok i h) hi)
theorem dInc_sum (ds : DShape) (sel : DVtx → Block) (u : Block) (p : u.Perm (ds.flatMap sel)) (f : Nat → DVert ds) (h : dInc ds sel f) (g : DVtx → Int) : tot u.attach (fun e => g (f e.val).val) = tot ds (fun v => (sel v).length * g v) := by
  have q : tot u.attach (fun e => g (f e.val).val) = tot u (fun i => g (f i).val) :=
    congrArg List.sum (List.attach_map_val (f:=fun i => g (f i).val))
  have perm {l r : Block} (a : l.Perm r) (z : Nat → Int) : tot l z=tot r z := by
    induction a <;> simp_all only [tc] <;> omega
  rw [q,perm p,dTot_flat]
  apply dTot_congr
  intro v hv
  let w : DVert ds := ⟨v,hv⟩
  have eq : tot (sel v) (fun i => g (f i).val) = tot (sel v) (fun _ => g v) := by
    apply dTot_congr
    intro i hi
    rw [h w i hi]
  rw [eq]
  have c (l : Block) : tot l (fun _ => g v) = l.length * g v := by
    induction l <;> simp_all only [tc,tn,List.length_nil,List.length_cons,Int.natCast_add,
      Int.natCast_zero,Int.natCast_one,Int.add_mul,Int.zero_mul,Int.one_mul] <;> omega
  exact c _
def dEdgeMap {ds : DShape} (u : Block) (f : Nat → DVert ds) :=
  fun e : DEdge u => f e.val
theorem dGraph_bal (ds : DShape) (u : Block) (hd : ds ∈ dShapes u.length u u) (t h : Nat → DVert ds) (ht : dInc ds Prod.fst t) (hh : dInc ds Prod.snd h) : balanced (dEdgeMap u t) (dEdgeMap u h) u.attach := by
  classical
  intro g
  let g' := fun v => if m : v∈ds then g ⟨v,m⟩ else 0
  have e (v : DVert ds) : g v = g' v.val := by simp [g',v.property]
  have sub (l : List (DEdge u)) :
      flux (dEdgeMap u t) (dEdgeMap u h) l g =
        tot l (fun i => g' (t i.val).val) - tot l (fun i => g' (h i.val).val) := by
    unfold flux
    induction l <;> simp_all only [tn,tc,dEdgeMap] <;> omega
  obtain ⟨pt,ph,deg⟩ := dShape_data _ _ _ _ hd
  rw [sub,dInc_sum _ _ _ pt t ht,dInc_sum _ _ _ ph h hh,Int.sub_eq_zero]
  apply dTot_congr
  intro v hv
  exact congrArg (fun l : Nat => (l:Int)*g' v) (deg _ hv).2
theorem dGraph_conn (ds : DShape) (u : Block) (hd : ds ∈ dShapes u.length u u) (t h : Nat → DVert ds) (ht : dInc ds Prod.fst t) (hh : dInc ds Prod.snd h) (k : dConn u ds) : joined (dEdgeMap u t) (dEdgeMap u h) u.attach := by
  classical
  intro P eq x y px
  let c := fun i => decide (P (t i))
  have mono : dMono c ds := by
    intro v hv
    let w : DVert ds := ⟨v,hv⟩
    refine ⟨decide (P w),?_,?_⟩
    · intro i hi
      simp only [c,ht w i hi]
    · intro i hi
      have hi' := (dShape_support u ds hd v hv).2 hi
      have e : P (t i) ↔ P (h i) := eq ⟨i,hi'⟩ (List.mem_attach _ _)
      rw [hh w i hi] at e
      simp only [c,e]
  have aux (v : DVert ds) : ∃ i∈u, t i=v := by
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ ((dShape_data _ _ _ _ hd).2.2 _ v.property).1
    exact ⟨i,(dShape_support u ds hd _ v.property).1 hi,ht v i hi⟩
  obtain ⟨i,hi,ti⟩ := aux x
  obtain ⟨j,hj,tj⟩ := aux y
  have e := k _ mono i hi j hj
  simpa [c,ti,tj,px] using e
def dGains (n : Nat) [NeZero n] (b : Times) (u : Block) :=
  fun e : DEdge u => Fin.ofNat n (b e.val)
theorem dGraph_test (ds : DShape) (u : Block) (hd : ds ∈ dShapes u.length u u) (t h : Nat → DVert ds) (ht : dInc ds Prod.fst t) (hh : dInc ds Prod.snd h) (vt : ∀ i∈u, i∈(t i).val.1) (vh : ∀ i∈u, i∈(h i).val.2) (k : dConn u ds) (b : Times) : dOK n b ds ↔ simpleTest (dEdgeMap u t) (dEdgeMap u h) (dGains n b u) := by
  constructor
  · rintro ⟨x,hx⟩
    let f := fun v : DVert ds => Classical.choose (hx v.val v.property)
    have ok (v : DVert ds) :
        dSame x v.val.1 (f v) ∧ dSame (dEnd b x) v.val.2 (f v) :=
      Classical.choose_spec (hx v.val v.property)
    have r : respects (dEdgeMap u t) (dEdgeMap u h) (dGains n b u) f := by
      intro i
      exact ((ok (h i.val)).2 i.val (vh i.val i.property)).symm.trans
        (congrArg (· + Fin.ofNat n (b i.val)) ((ok (t i.val)).1 i.val (vt i.val i.property)))
    intro z w q _
    have e := propagate _ _ _ _ r z z w q
    rw [comm] at e
    exact ((move _ _ _).mp e.symm).trans (ai _)
  · intro test
    have conn := strong_connected _ _ u.attach (dGraph_bal ds u hd t h ht hh)
      (dGraph_conn ds u hd t h ht hh k)
    obtain ⟨f,⟨r,_⟩,_⟩ := (consistent_cycles _ _ _ conn (t 0)).mp test 0
    refine ⟨fun i => f (t i),?_⟩
    intro v hv
    let w : DVert ds := ⟨v,hv⟩
    refine ⟨f w,fun i hi => congrArg f (ht w i hi),?_⟩
    intro i hi
    have hi' := (dShape_support u ds hd v hv).2 hi
    have e : f (h i) = f (t i) + Fin.ofNat n (b i) := r ⟨i,hi'⟩
    rw [hh w i hi] at e
    exact e.symm
def dFamily (n m : Nat) (b c : Times) (u : Block) :=
  ∀ r s, u.Perm (r++s) → ((r.map b).sum=n ↔ (r.map c).sum=m)
theorem dFamily_sub (n m : Nat) (b c : Times) (u r s : Block) (eq : dFamily n m b c u) (p : u.Perm (r++s)) : dFamily n m b c r := by
  intro a v h
  apply eq _ (v++s)
  simpa only [List.append_assoc] using p.trans (h.append_right s)
theorem dSubset_perm (u v : Block) (nd : v.Nodup) (sub : v ⊆ u) : ∃ w, u.Perm (v++w) := by
  induction v generalizing u with
  | nil => exact ⟨u,.refl _⟩
  | cons a v ih =>
    have p : u.Perm (a::u.erase a) := List.perm_cons_erase (sub (by simp))
    obtain ⟨h,d⟩ := List.nodup_cons.mp nd
    have k : v ⊆ u.erase a := by
      intro i hi
      have ne : i≠a := by rintro rfl; contradiction
      exact (List.mem_cons.mp (p.mem_iff.mp (sub (by simp [hi])))).resolve_left ne
    obtain ⟨w,q⟩ := ih _ d k
    exact ⟨w,p.trans (q.cons a)⟩
omit [NeZero n] in
theorem dCycle_F (b : Times) (u r s : Block) (p : u.Perm (r++s)) (pos : ∀ i, 0<b i) (m : (u.map b).sum=3*n) : n ∣ (r.map b).sum ↔ r=[] ∨ s=[] ∨ (r.map b).sum=n ∨ (s.map b).sum=n := by
  have w := dMass_cut b _ _ _ p
  constructor
  · intro d
    by_cases hr : r=[]
    · exact .inl hr
    by_cases hs : s=[]
    · exact .inr (.inl hs)
    have := dProper_n b r s pos hr hs (by omega) d
    exact .inr (.inr (by omega))
  · rintro (h|h|h|h)
    · simp [h]
    · simp [h] at w; exact ⟨3,by omega⟩
    · rw [h]; exact Nat.dvd_refl _
    · exact ⟨2,by omega⟩
variable {m : Nat} [NeZero m]
omit [NeZero n] [NeZero m] in
theorem dCycle_equiv (b c : Times) (u : Block) (eq : dFamily n m b c u) (pos : ∀ i, 0<b i) (massB : (u.map b).sum=3*n) (pos' : ∀ i, 0<c i) (massC : (u.map c).sum=3*m) (r : Block) (nd : r.Nodup) (sub : r ⊆ u) : n ∣ (r.map b).sum ↔ m ∣ (r.map c).sum := by
  obtain ⟨s,p⟩ := dSubset_perm _ _ nd sub
  have q := p.trans List.perm_append_comm
  rw [dCycle_F b _ _ _ p pos massB,dCycle_F c _ _ _ p pos' massC,eq _ _ p,eq _ _ q]
theorem dGraph_equiv (b c : Times) (u : Block) (eq : dFamily n m b c u) (pos : ∀ i, 0<b i) (massB : (u.map b).sum=3*n) (pos' : ∀ i, 0<c i) (massC : (u.map c).sum=3*m) (r : Block) (sub : r ⊆ u) (ds : DShape) (t h : Nat → DVert ds) : simpleTest (dEdgeMap r t) (dEdgeMap r h) (dGains n b r) ↔ simpleTest (dEdgeMap r t) (dEdgeMap r h) (dGains m c r) := by
  have w (l : List (DEdge r)) (nd : (l.map (dEdgeMap r t)).Nodup) :
      (l.map Subtype.val).Nodup := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons,List.nodup_cons] at nd ⊢
      refine ⟨?_,ih nd.2⟩
      intro e
      obtain ⟨i,hi,he⟩ := List.mem_map.mp e
      exact nd.1 (List.mem_map.mpr ⟨i,hi,congrArg t he⟩)
  have g (l : List (DEdge r)) (nd : (l.map (dEdgeMap r t)).Nodup) :
      gainSum (dGains n b r) l=0 ↔ gainSum (dGains m c r) l=0 := by
    have hs : l.map Subtype.val ⊆ u := by
      intro i hi
      obtain ⟨j,_,e⟩ := List.mem_map.mp hi
      exact sub (e ▸ j.property)
    have k := dCycle_equiv b c u eq pos massB pos' massC _ (w l nd) hs
    change gainSum (fun i => Fin.ofNat n (b i.val)) l = 0 ↔
      gainSum (fun i => Fin.ofNat m (c i.val)) l = 0
    rw [cycle_mod (fun i : DEdge r => b i.val),cycle_mod (fun i : DEdge r => c i.val)]
    simpa only [List.map_map,Function.comp_def] using k
  exact ⟨fun f x l p nd => (g l nd).mp (f x l p nd),
    fun f x l p nd => (g l nd).mpr (f x l p nd)⟩
theorem dH_invariant (b c : Times) (u : Block) (eq : dFamily n m b c u) (pos : ∀ i, 0<b i) (massB : (u.map b).sum=3*n) (pos' : ∀ i, 0<c i) (massC : (u.map c).sum=3*m) (r : Block) (nd : r.Nodup) (sub : r ⊆ u) : dH n b r=dH m c r := by
  by_cases ne : r=[]
  · have ok (j : Nat) [NeZero j] (a : Times) : dOK j a [] :=
      ⟨fun _ => 0,by simp [dLocal]⟩
    subst r
    simp only [dH,dShapes,ite_true,tc,tn,Int.add_zero]
    split <;> split <;> first | rfl | exact False.elim (by rename_i a h; exact h ⟨a.1,ok _ _⟩) | exact False.elim (by rename_i h a; exact h ⟨a.1,ok _ _⟩)
  apply dTot_congr
  intro ds hd
  by_cases k : dConn r ds
  · obtain ⟨pt,ph,_⟩ := dShape_data _ _ _ _ hd
    obtain ⟨t,ht,vt⟩ := dInc_exists _ _ _ pt nd ne
    obtain ⟨h,hh,vh⟩ := dInc_exists _ _ _ ph nd ne
    have e : dOK n b ds ↔ dOK m c ds := by
      rw [dGraph_test ds r hd t h ht hh vt vh k,dGraph_test ds r hd t h ht hh vt vh k]
      exact dGraph_equiv b c u eq pos massB pos' massC r sub ds t h
    by_cases h : dOK n b ds
    · simp only [k,h,e.mp h,and_self,ite_true]
    · simp only [k,h,mt e.mpr h,true_and,ite_false]
  · simp only [k,false_and,ite_false]
theorem dFirst_perm (u : Block) (p : Block × Block) (h : p∈dFirst u) : u.Perm (p.1++p.2) := by
  cases u with
  | nil => simp [dFirst] at h
  | cons a u =>
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact (dCut_perm u q hq).cons a
omit [NeZero n] [NeZero m] in
theorem dPairs_invariant (b c : Times) (u : Block) (eq : dFamily n m b c u) : dPairs n b u=dPairs m c u := by
  apply List.filter_congr
  intro p hp
  have e := dFirst_perm _ _ hp
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,beq_iff_eq,eq _ _ e,eq _ _ (e.trans List.perm_append_comm)]
omit [NeZero n] [NeZero m] in
theorem dTriples_invariant (b c : Times) (u : Block) (eq : dFamily n m b c u) : dTriples n b u=dTriples m c u := by
  apply flat_eq
  intro p hp
  have e := dFirst_perm _ _ hp
  have q := dFamily_sub n m b c u p.2 p.1 eq (e.trans List.perm_append_comm)
  simp only [eq _ _ e,dPairs_invariant b c _ q]
theorem dCoefficients_invariant (b c : Times) (u : Block) (nd : u.Nodup) (eq : dFamily n m b c u) (pos : ∀ i, 0<b i) (massB : (u.map b).sum=3*n) (pos' : ∀ i, 0<c i) (massC : (u.map c).sum=3*m) : dH n b u=dH m c u ∧ dLinear n b u=dLinear m c u ∧ dQuad n b u=dQuad m c u := by
  have e := dH_invariant b c u eq pos massB pos' massC
  refine ⟨e _ nd (fun _ h => h),?_,?_⟩
  · apply dTot_congr
    intro p hp
    have perm := dFirst_perm _ _ hp
    obtain ⟨r,s,_⟩ := List.nodup_append.mp (perm.nodup nd)
    have a := e _ r (fun _ h => perm.symm.subset (List.mem_append.mpr (.inl h)))
    have d := e _ s (fun _ h => perm.symm.subset (List.mem_append.mpr (.inr h)))
    simp only [a,d,eq _ _ perm,eq _ _ (perm.trans List.perm_append_comm)]
  · simp only [dQuad,dTriples_invariant b c _ eq]
def dLengths (l : Block) : Times := fun i => l[i]?.getD 1
theorem dLengths_map (l : Block) : (List.range l.length).map (dLengths l) = l := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp only [List.getElem_map,List.getElem_range,dLengths,List.getElem?_eq_getElem hi,Option.getD_some]
theorem dLengths_pos (l : Block) (p : ∀ a∈l, 0<a) : ∀ i, 0<dLengths l i := by
  intro i
  by_cases h : i < l.length
  · simpa only [dLengths,List.getElem?_eq_getElem h,Option.getD_some] using p _ (List.getElem_mem h)
  · simp [dLengths,List.getElem?_eq_none (Nat.le_of_not_lt h)]
theorem dQuadratic_input (a : Nat) (as : Block) (hn : 1<n)
    (lengths : ∀ i∈a::as, 0<i ∧ i<n) (mass : a+as.sum=2*n+1) :
    let l := (a::as)++[n-1]
    let b := dLengths l
    let u := List.range l.length
    placements as (arc (0 : Fin n) a) =
      dH n b u + (n:Int)*dLinear n b u + (n:Int)^2*dQuad n b u ∧
    (0 < dQuad n b u ↔ dTriples n b u ≠ []) := by
  intro l b u
  have pos : ∀ i, 0<b i := by
    apply dLengths_pos
    intro i hi
    rcases List.mem_append.mp hi with h|h
    · exact (lengths i h).1
    · simp only [List.mem_singleton] at h; omega
  exact ⟨dQuadratic_formula b u List.nodup_range pos as a mass (dLengths_map l),dQuad_positive _ _ _⟩
theorem dNodup_flat {A B : Type} (l : List A) (nd : l.Nodup) (f : A → List B) (single : ∀ a∈l, (f a).Nodup) (left : ∀ a∈l, ∀ b∈l, ∀ x∈f a, x∈f b → a=b) : (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h,n⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨single _ (by simp),ih n (fun b hb => single _ (by simp [hb]))
      (fun b hb c hc => left b (by simp [hb]) c (by simp [hc])),?_⟩
    intro x hx y hy e
    subst y
    obtain ⟨b,hb,m⟩ := List.mem_flatMap.mp hy
    have q := left a (by simp) b (by simp [hb]) x hx m
    exact h (q.symm ▸ hb)
theorem dCut_recover (u : Block) (nd : u.Nodup) (p q : Block × Block) (hp : p∈cuts u) (hq : q∈cuts u) (e : p.1=q.1) : p=q := by
  have aux (v) (hv : v∈cuts u) :
      v=(u.filter (dFlag v.1),u.filter fun i => !dFlag v.1 i) :=
    dCut_eq u v _ hv (fun _ h => by simp [dFlag,h])
      (fun i h => by simp [dFlag,dCut_disjoint _ _ hv nd i h])
  have k := aux p hp
  rw [e] at k
  exact k.trans (aux q hq).symm
theorem dFirst_nd (u : Block) (nd : u.Nodup) : (dFirst u).Nodup := by
  cases u with
  | nil => simp [dFirst]
  | cons a u =>
    apply (dCuts_nd u (List.nodup_cons.mp nd).2).map
    rintro ⟨x,y⟩ ⟨v,w⟩ h e
    simp at e
    exact h (Prod.ext e.1 e.2)
theorem dFirst_recover (u : Block) (nd : u.Nodup) (p q : Block × Block) (hp : p∈dFirst u) (hq : q∈dFirst u) (e : p.1=q.1) : p=q := by
  cases u with
  | nil => simp [dFirst] at hp
  | cons a u =>
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hq
    rw [dCut_recover u (List.nodup_cons.mp nd).2 _ _ hr hs (List.cons.inj e).2]
theorem dTriples_nd (n : Nat) (b : Times) (u : Block) (nd : u.Nodup) : (dTriples n b u).Nodup := by
  unfold dTriples
  apply dNodup_flat _ (dFirst_nd u nd)
  · intro p hp
    split
    · have ns := (List.nodup_append.mp ((dFirst_perm _ _ hp).nodup nd)).2.1
      have np : (dPairs n b p.2).Nodup :=
        (dFirst_nd p.2 ns).sublist List.filter_sublist
      exact np.map _ (fun _ _ h e => h (Prod.mk.inj e).2)
    · simp
  · intro p hp q hq x hx hy
    split at hx <;> try (simp at hx; done)
    split at hy <;> try (simp at hy; done)
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨w,_,e⟩ := List.mem_map.mp hy
    exact dFirst_recover _ nd _ _ hp hq (Prod.mk.inj e).1.symm
theorem dShapes_nd (k : Nat) (u v : Block) (nd : u.Nodup) (nv : v.Nodup) : (dShapes k u v).Nodup := by
  induction k generalizing u v with
  | zero =>
    cases u with
    | nil => rw [dShapes]; split <;> simp
    | cons => simp [dShapes]
  | succ k ih =>
    cases u with
    | nil => rw [dShapes]; split <;> simp
    | cons a u =>
      have nu := (List.nodup_cons.mp nd).2
      rw [dShapes]
      apply dNodup_flat _ (dCuts_nd u nu)
      · intro p hp
        apply dNodup_flat _ (dCuts_nd v nv)
        · intro q hq
          split
          · have np := (List.nodup_append.mp ((dCut_perm _ _ hp).nodup nu)).2.1
            have nq := (List.nodup_append.mp ((dCut_perm _ _ hq).nodup nv)).2.1
            exact (ih _ _ np nq).map _ (fun _ _ h e => h (List.cons.inj e).2)
          · simp
        · intro q hq r hr x hx hy
          split at hx <;> try (simp at hx; done)
          split at hy <;> try (simp at hy; done)
          obtain ⟨l,_,rfl⟩ := List.mem_map.mp hx
          obtain ⟨w,_,e⟩ := List.mem_map.mp hy
          exact dCut_recover _ nv _ _ hq hr (Prod.mk.inj (List.cons.inj e).1).2.symm
      · intro p hp r hr x hx hy
        obtain ⟨q,_,hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨s,_,hy⟩ := List.mem_flatMap.mp hy
        split at hx <;> try (simp at hx; done)
        split at hy <;> try (simp at hy; done)
        obtain ⟨l,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨w,_,e⟩ := List.mem_map.mp hy
        exact dCut_recover _ nu _ _ hp hr (List.cons.inj (Prod.mk.inj (List.cons.inj e).1).1).2.symm
theorem dCuts_swap (u : Block) (f : Block × Block → Int) : tot (cuts u) f = tot (cuts u) (fun p => f (p.2,p.1)) := by
  induction u generalizing f with
  | nil => rfl
  | cons a u ih =>
    have step (g : Block × Block → Int) :
        tot (cuts (a::u)) g =
          tot (cuts u) (fun p => g (a::p.1,p.2)) +
          tot (cuts u) (fun p => g (p.1,a::p.2)) := by
      simp [tot,cuts,Function.comp_def]
    rw [step,step,Int.add_comm]
    congr 1
    · exact ih (fun p => f (p.1,a::p.2))
    · exact ih (fun p => f (a::p.1,p.2))
theorem dLinear_family (b : Times) (u : Block) (m : (u.map b).sum=3*n) : dLinear n b u = tot ((cuts u).filter fun p => (p.1.map b).sum == n) (fun p => dC p.1 * dH n b p.2) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  cases u with
  | nil => simp at m; omega
  | cons a u =>
    let f := fun (p : Block × Block) =>
      if (p.1.map b).sum=n then dC p.1*dH n b p.2 else 0
    rw [dTot_filter]
    simp only [beq_iff_eq]
    have step : tot (cuts (a::u)) f =
        tot (cuts u) (fun p => f (a::p.1,p.2)) +
        tot (cuts u) (fun p => f (p.1,a::p.2)) := by simp [tot,cuts,Function.comp_def]
    rw [step,dCuts_swap u (fun p => f (p.1,a::p.2)),← dTot_add]
    have mp {A B : Type} (l : List A) (g : A → B) (h : B → Int) :
        tot (l.map g) h = tot l (fun i => h (g i)) := by simp [tot,Function.comp_def]
    rw [dLinear,dFirst,mp]
    apply dTot_congr
    intro p hp
    have w := dMass_cut b (a::u) (a::p.1) p.2 ((dCut_perm u p hp).cons a)
    by_cases h : ((a::p.1).map b).sum=n
    · have z : (p.2.map b).sum≠n := by omega
      simp only [f,h,z,ite_true,ite_false,Int.add_zero]
    · simp only [f,h,ite_false,Int.zero_add]
end Circle
namespace Circle
variable {n : Nat} {V : Type}
def familyFew (b : Times) (n : Nat) (l : Block) : Blocks :=
  ((cuts l).map Prod.fst).filter fun a => decide (wtPth b a=n)
theorem subsetFew (l a : Block) : a ∈ (cuts l).map Prod.fst ↔ a.Sublist l := by
  induction l generalizing a with
  | nil => simp [cuts]
  | cons i l ih =>
    have e : (cuts (i::l)).map Prod.fst =
        ((cuts l).map Prod.fst).map (i::·) ++ (cuts l).map Prod.fst := by
      simp [cuts, Function.comp_def]
    rw [e,List.mem_append,List.mem_map]
    constructor
    · rintro (⟨z,hz,rfl⟩ | h)
      · exact (ih z |>.mp hz).cons_cons i
      exact (ih a |>.mp h).cons i
    · intro h
      cases h with
      | cons _ hs => exact Or.inr ((ih _).mpr hs)
      | cons_cons _ hs => exact Or.inl ⟨_,(ih _).mpr hs,rfl⟩
theorem familyMemFew (b : Times) (n : Nat) (l a : Block) : a∈familyFew b n l ↔ a.Sublist l ∧ wtPth b a=n := by
  rw [familyFew,List.mem_filter,subsetFew,decide_eq_true_eq]
theorem familyNodupFew (b : Times) (n : Nat) (l : Block) (dl : l.Nodup) : (familyFew b n l).Nodup := by
  apply List.Nodup.sublist List.filter_sublist
  induction l with
  | nil => simp [cuts]
  | cons i l ih =>
    obtain ⟨hi,dl⟩ := List.nodup_cons.mp dl
    have e : (cuts (i::l)).map Prod.fst =
        ((cuts l).map Prod.fst).map (i::·) ++ (cuts l).map Prod.fst := by
      simp [cuts,Function.comp_def]
    rw [e,List.nodup_append]
    refine ⟨injMapPth _ _ (by simp) (ih dl), ih dl,?_⟩
    intro a ha c hc he
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    subst c
    exact hi (((subsetFew _ _).mp hc).subset (by simp))
theorem familyAllFew (b : Times) (n : Nat) (l : Block) (dl : l.Nodup) (a : Block) (da : a.Nodup) (ha : a ⊆ l) (wa : wtPth b a=n) : ∃ c∈familyFew b n l, a.Perm c := by
  have p : a.Perm (insidePth l a) := by
    apply extPth _ _ da (dl.sublist List.filter_sublist)
    intro i
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun g => ⟨ha g,g⟩,And.right⟩
  exact ⟨_, (familyMemFew _ _ _ _).mpr ⟨List.filter_sublist,
    (time_weight b _ _ p.symm).trans wa⟩,p⟩
theorem distinctFew (a c : Block) (ha : a≠[]) (d : (a++c).Nodup) : ¬a.Perm c := by
  intro e
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ ha
  exact (List.nodup_append.mp d).2.2 i hi i (e.mem_iff.mp hi) rfl
theorem threeMembersFew (F : Blocks) (a c d : Block) (ma : a∈F) (mc : c∈F) (md : d∈F) (ac : a≠c) (ad : a≠d) (cd : c≠d) (q : F.length ≤ 3) : F.Perm [a,c,d] := by
  have e := List.perm_cons_erase ma
  have ec := List.perm_cons_erase (List.mem_erase_of_ne ac.symm |>.mpr mc)
  have ed := List.perm_cons_erase (List.mem_erase_of_ne cd.symm |>.mpr
    (List.mem_erase_of_ne ad.symm |>.mpr md))
  have p := e.trans ((ec.trans (ed.cons c)).cons a)
  have s := p.length_eq
  simp only [List.length_cons] at s
  rwa [List.length_eq_zero_iff.mp (show ((F.erase a).erase c |>.erase d).length=0 by omega)] at p
theorem tripleFamilyFew [NeZero n] (b : Times) (l a c d : Block) (dl : l.Nodup) (q : (familyFew b n l).length ≤ 3) (p : l.Perm (a++c++d)) (wa : wtPth b a=n) (wc : wtPth b c=n) (wd : wtPth b d=n) : ∃ x y z, (familyFew b n l).Perm [x,y,z] ∧ a.Perm x ∧ c.Perm y ∧ d.Perm z := by
  have h := dl.perm p
  obtain ⟨h₁,hd,h₂⟩ := List.nodup_append.mp h
  obtain ⟨ha,hc,_⟩ := List.nodup_append.mp h₁
  have ha' : (a++d).Nodup := h.sublist ((List.sublist_append_left a c).append_right d)
  have hc' : (c++d).Nodup := h.sublist ((List.sublist_append_right a c).append_right d)
  have hn : n≠0 := NeZero.ne _
  have na : a≠[] := by intro e; subst a; exact hn wa.symm
  have nc : c≠[] := by intro e; subst c; exact hn wc.symm
  obtain ⟨x,mx,px⟩ := familyAllFew b n l dl a ha
    (fun _ hi => p.mem_iff.mpr (by simp [hi])) wa
  obtain ⟨y,my,py⟩ := familyAllFew b n l dl c hc
    (fun _ hi => p.mem_iff.mpr (by simp [hi])) wc
  obtain ⟨z,mz,pz⟩ := familyAllFew b n l dl d hd
    (fun _ hi => p.mem_iff.mpr (by simp [hi])) wd
  refine ⟨x,y,z,threeMembersFew _ _ _ _ mx my mz ?_ ?_ ?_ q,px,py,pz⟩
  · rintro rfl; exact distinctFew _ _ na h₁ (px.trans py.symm)
  · rintro rfl; exact distinctFew _ _ na ha' (px.trans pz.symm)
  · rintro rfl; exact distinctFew _ _ nc hc' (py.trans pz.symm)
theorem noTripleFew [NeZero n] (b : Times) (l : Block) (dl : l.Nodup) (q : (familyFew b n l).length < 3) : noTriplePth b n l := by
  intro a c d p wa wc wd
  obtain ⟨x,y,z,e,_⟩ := tripleFamilyFew b l a c d dl (by omega) p wa wc wd
  have s := e.length_eq
  simp at s
  omega
def atomicFew (b : Times) (n : Nat) (l : Block) :=
  ∀ a c : Block, a.Nodup → c.Nodup → a ⊆ l → c ⊆ l →
    wtPth b a=n → wtPth b c=n → ∀ i, i∈a → i∈c → a.Perm c
theorem tripleAtomicFew [NeZero n] (b : Times) (l : Block) (dl : l.Nodup) (q : (familyFew b n l).length ≤ 3) (yes : ¬noTriplePth b n l) : atomicFew b n l := by
  have ex : ∃ u v w : Block, l.Perm (u++v++w) ∧
      wtPth b u=n ∧ wtPth b v=n ∧ wtPth b w=n := by
    apply Classical.byContradiction; intro h
    exact yes (fun a c d p x y z => h ⟨a,c,d,p,x,y,z⟩)
  obtain ⟨u,v,w,p,e,g,j⟩ := ex
  obtain ⟨x,y,z,r,px,py,pz⟩ := tripleFamilyFew b l u v w dl q p e g j
  have d := dl.perm (p.trans ((px.append py).append pz))
  obtain ⟨d₁,_,dz⟩ := List.nodup_append.mp d
  have d₂ := (List.nodup_append.mp d₁).2.2
  intro a c da dc ha hc wa wc i ia ic
  obtain ⟨s,ms,ps⟩ := familyAllFew b n l dl a da ha wa
  obtain ⟨t,mt,pt⟩ := familyAllFew b n l dl c dc hc wc
  have is' := ps.mem_iff.mp ia
  have it := pt.mem_iff.mp ic
  have xy (u : i∈x) (v : i∈y) := d₂ i u i v rfl
  have xz (u : i∈x) (v : i∈z) := dz i (by simp [u]) i v rfl
  have yz (u : i∈y) (v : i∈z) := dz i (by simp [u]) i v rfl
  have hs := r.mem_iff.mp ms
  have ht := r.mem_iff.mp mt
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs ht
  have eq : s=t := by grind
  subst t
  exact ps.trans pt.symm
theorem indivisibleFew [NeZero n] (b : Times) (pos : ∀ i, 0 < b i) (l a u v : Block) (dl : l.Nodup) (mass : wtPth b l=3*n) (atom : atomicFew b n l) (da : a.Nodup) (ha : a ⊆ l) (wa : wtPth b a=n) (p : l.Perm (u++v)) (div : n ∣ wtPth b u) (i j : Nat) (ia : i∈a) (ja : j∈a) (iu : i∈u) (jv : j∈v) : False := by
  obtain ⟨du,dv,dis⟩ := List.nodup_append.mp (dl.perm p)
  have hu : u ⊆ l := fun _ h => p.mem_iff.mpr (by simp [h])
  have hv : v ⊆ l := fun _ h => p.mem_iff.mpr (by simp [h])
  have su := positivePth b pos u (by rintro rfl; simp at iu)
  have sv := positivePth b pos v (by rintro rfl; simp at jv)
  have m : wtPth b l=wtPth b (u++v) := time_weight _ _ _ p
  rw [appendPth] at m
  have alt : wtPth b u=n ∨ wtPth b v=n := by
    obtain ⟨k,hk⟩ := div
    have lt : k<3 := by
      apply Classical.byContradiction; intro e
      have r := Nat.mul_le_mul_left n (show 3≤k by omega)
      rw [Nat.mul_comm n 3] at r
      omega
    rcases (show k=0 ∨ k=1 ∨ k=2 from by omega) with rfl|rfl|rfl <;>
      simp only [Nat.mul_zero,Nat.mul_one,Nat.mul_two] at hk <;> omega
  rcases alt with wu|wv
  · exact dis j ((atom _ _ da du ha hu wa wu _ ia iu).mem_iff.mp ja) j jv rfl
  · exact dis i iu i ((atom _ _ da dv ha hv wa wv _ ja jv).mem_iff.mp ia) rfl
def loopFew (t h : Nat → V) (a : Block) := ∃ x, traceWalk t h x a x
def meetsFew (t : Nat → V) (a c : Block) (x : V) := x∈a.map t ∧ x∈c.map t
theorem arcFew (t h : Nat → V) (a : Block) (w : loopFew t h a) (x y : V) (nx : x∈a.map t) (ny : y∈a.map t) (ne : x≠y) : ∃ u v : Block, a.Perm (u++v) ∧ u≠[] ∧ v≠[] ∧ traceWalk t h x u y ∧ traceWalk t h y v x := by
  obtain ⟨z,wz⟩ := w
  obtain ⟨r,s,e,wr,ws⟩ := split_seen t h z x a wz (Or.inr (List.mem_map.mp nx))
  have p : a.Perm (s++r) := by rw [e]; exact List.perm_append_comm
  have q := (trace_join t h x x s r).mpr ⟨z,ws,wr⟩
  have m := (p.map t).mem_iff.mp ny
  obtain ⟨u,v,g,wu,wv⟩ := split_seen t h x y (s++r) q (Or.inr (List.mem_map.mp m))
  rw [g] at p
  refine ⟨u,v,p,?_,?_,wu,wv⟩
  · rintro rfl; exact ne wu
  · rintro rfl; exact ne (Eq.symm wv)
theorem loopDivFew [NeZero n] (t h : Nat → V) (b : Times) (f : V → Fin n) (q : respects t h (fun i => Fin.ofNat n (b i)) f) (u : Block) (w : loopFew t h u) : n ∣ wtPth b u := by
  obtain ⟨x,wx⟩ := w
  have e := propagate _ _ _ _ q _ _ _ wx
  rw [comm] at e
  exact (cycle_mod b u).mp (((move _ _ _).mp e.symm).trans (ai _))
theorem singleMeetingFew [NeZero n] (t h : Nat → V) (b : Times) (f : V → Fin n) (q : respects t h (fun i => Fin.ofNat n (b i)) f) (pos : ∀ i, 0 < b i) (l a c r : Block) (dl : l.Nodup) (mass : wtPth b l=3*n) (atom : atomicFew b n l) (p : l.Perm (a++c++r)) (wa : wtPth b a=n) (ca : loopFew t h a) (cc : loopFew t h c) (x y : V) (mx : meetsFew t a c x) (my : meetsFew t a c y) : x=y := by
  apply Classical.byContradiction; intro ne
  obtain ⟨u,v,pa,nu,nv,wu,_⟩ := arcFew t h a ca x y mx.1 my.1 ne
  obtain ⟨s,z,pc,_,_,ws,_⟩ := arcFew t h c cc y x my.2 mx.2 (Ne.symm ne)
  obtain ⟨i,iu⟩ := List.exists_mem_of_ne_nil _ nu
  obtain ⟨j,jv⟩ := List.exists_mem_of_ne_nil _ nv
  have div := loopDivFew t h b f q (u++s)
    ⟨x,(trace_join _ _ _ _ _ _).mpr ⟨y,wu,ws⟩⟩
  have g : l.Perm ((u++s)++(v++z++r)) := by
    apply (p.trans ((pa.append pc).append_right r)).trans
    apply List.perm_iff_count.mpr
    intro i
    simp only [List.count_append]
    omega
  apply indivisibleFew b pos l a _ _ dl mass atom
    (List.nodup_append.mp (List.nodup_append.mp (dl.perm p)).1).1
    (fun _ h => p.mem_iff.mpr (by simp [h])) wa g div i j
    (pa.mem_iff.mpr (by simp [iu])) (pa.mem_iff.mpr (by simp [jv])) (by simp [iu]) (by simp [jv])
theorem noTriangleFew [NeZero n] (t h : Nat → V) (b : Times) (f : V → Fin n) (q : respects t h (fun i => Fin.ofNat n (b i)) f) (pos : ∀ i, 0 < b i) (l a c d : Block) (dl : l.Nodup) (mass : wtPth b l=3*n) (atom : atomicFew b n l) (p : l.Perm (a++c++d)) (wa : wtPth b a=n) (ca : loopFew t h a) (cc : loopFew t h c) (cd : loopFew t h d) (x y z : V) (mx : meetsFew t a c x) (my : meetsFew t c d y) (mz : meetsFew t d a z) (xy : x≠y) (yz : y≠z) (zx : z≠x) : False := by
  obtain ⟨u,v,pa,nu,nv,wu,_⟩ := arcFew t h a ca z x mz.2 mx.1 zx
  obtain ⟨s,r,pc,_,_,ws,_⟩ := arcFew t h c cc x y mx.2 my.1 xy
  obtain ⟨o,k,pd,_,_,wo,_⟩ := arcFew t h d cd y z my.2 mz.1 yz
  obtain ⟨i,iu⟩ := List.exists_mem_of_ne_nil _ nu
  obtain ⟨j,jv⟩ := List.exists_mem_of_ne_nil _ nv
  have div := loopDivFew t h b f q (u++s++o)
    ⟨z,(trace_join _ _ _ _ _ _).mpr ⟨y,(trace_join _ _ _ _ _ _).mpr ⟨x,wu,ws⟩,wo⟩⟩
  have g : l.Perm ((u++s++o)++(v++r++k)) := by
    apply (p.trans ((pa.append pc).append pd)).trans
    apply List.perm_iff_count.mpr
    intro e
    simp only [List.count_append]
    omega
  apply indivisibleFew b pos l a _ _ dl mass atom
    (List.nodup_append.mp (List.nodup_append.mp (dl.perm p)).1).1
    (fun _ h => p.mem_iff.mpr (by simp [h])) wa g div i j
    (pa.mem_iff.mpr (by simp [iu])) (pa.mem_iff.mpr (by simp [jv])) (by simp [iu]) (by simp [jv])
def touchFew (t : Nat → V) (a c : Block) := ∃ x, meetsFew t a c x
theorem touchCommFew (t : Nat → V) (a c : Block) : touchFew t a c ↔ touchFew t c a := by simp [touchFew,meetsFew,and_comm]
theorem touchingFew (t h : Nat → V) (l a c : Block) (bal : balanced t h l) (con : joined t h l) (p : l.Perm (a++c)) (na : a≠[]) (nc : c≠[]) (ca : loopFew t h a) : touchFew t a c := by
  apply Classical.byContradiction; intro e
  obtain ⟨z,wz⟩ := ca
  have cl : ∀ i∈l, t i∈a.map t → h i∈a.map t := by
    intro i hi mi
    rcases List.mem_append.mp (p.mem_iff.mp hi) with u|u
    · rcases head_seen t h z a wz i u with g|g
      · rw [g]
        cases a with
        | nil => contradiction
        | cons j a => rw [traceWalk] at wz; simp [wz.1]
      · exact List.mem_map.mpr g
    · exact False.elim (e ⟨_,mi,List.mem_map.mpr ⟨_,u,rfl⟩⟩)
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ na
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ nc
  have m := con (fun x => x∈a.map t) (flux_closed t h l _ cl bal)
    (t i) (t j) (List.mem_map.mpr ⟨i,hi,rfl⟩)
  exact e ⟨_,m,List.mem_map.mpr ⟨_,hj,rfl⟩⟩
def centralFew (t : Nat → V) (a c d : Block) :=
  (∃ x y, meetsFew t a c x ∧ meetsFew t a d y ∧ x≠y) ∧ ¬touchFew t c d
def shapesFew (t : Nat → V) (a c d : Block) :=
  (∃ x, x∈a.map t ∧ x∈c.map t ∧ x∈d.map t) ∨
  centralFew t a c d ∨ centralFew t c d a ∨ centralFew t d a c
theorem centralOfFew (t : Nat → V) (a c d : Block) (u : touchFew t a c) (v : touchFew t d a) (w : ¬touchFew t c d) : centralFew t a c d := by
  obtain ⟨x,hx⟩ := u
  obtain ⟨y,hy⟩ := v
  exact ⟨⟨x,y,hx,hy.symm,fun e => w ⟨x,hx.2,e.symm ▸ hy.1⟩⟩,w⟩
theorem touchEitherFew [NeZero n] (t h : Nat → V) (b : Times) (l a c d : Block) (bal : balanced t h l) (con : joined t h l) (p : l.Perm (a++c++d)) (wa : wtPth b a=n) (wc : wtPth b c=n) (ca : loopFew t h a) : touchFew t a c ∨ touchFew t d a := by
  have na : a≠[] := by rintro rfl; exact NeZero.ne n wa.symm
  have nc : c≠[] := by rintro rfl; exact NeZero.ne n wc.symm
  rw [List.append_assoc] at p
  obtain ⟨x,m,g⟩ := touchingFew _ _ _ _ _ bal con p na (by simp [nc]) ca
  rw [List.map_append,List.mem_append] at g
  exact g.elim (fun u => Or.inl ⟨x,m,u⟩) (fun u => Or.inr ⟨x,u,m⟩)
theorem rotateTripleFew (l a c d : Block) (p : l.Perm (a++c++d)) : l.Perm (c++d++a) := by
  rw [List.append_assoc] at p
  exact p.trans List.perm_append_comm
theorem threeShapesFew [NeZero n] (t h : Nat → V) (b : Times) (f : V → Fin n) (q : respects t h (fun i => Fin.ofNat n (b i)) f) (pos : ∀ i, 0 < b i) (l a c d : Block) (dl : l.Nodup) (mass : wtPth b l=3*n) (few : (familyFew b n l).length ≤ 3) (bal : balanced t h l) (con : joined t h l) (p : l.Perm (a++c++d)) (wa : wtPth b a=n) (wc : wtPth b c=n) (wd : wtPth b d=n) (ca : loopFew t h a) (cc : loopFew t h c) (cd : loopFew t h d) : shapesFew t a c d := by
  have atom := tripleAtomicFew b l dl few (fun no => no _ _ _ p wa wc wd)
  have pc := rotateTripleFew _ _ _ _ p
  have pd := rotateTripleFew _ _ _ _ pc
  have u := touchEitherFew t h b _ _ _ _ bal con p wa wc ca
  have v := touchEitherFew t h b _ _ _ _ bal con pc wc wd cc
  have w := touchEitherFew t h b _ _ _ _ bal con pd wd wa cd
  by_cases ac : touchFew t a c
  · by_cases cf : touchFew t c d
    · by_cases da : touchFew t d a
      · obtain ⟨x,hx⟩ := ac
        obtain ⟨y,hy⟩ := cf
        obtain ⟨z,hz⟩ := da
        left
        by_cases xy : x=y
        · subst y; exact ⟨x,hx.1,hx.2,hy.2⟩
        by_cases yz : y=z
        · subst z; exact ⟨y,hz.2,hy.1,hy.2⟩
        by_cases zx : z=x
        · subst z; exact ⟨x,hx.1,hx.2,hz.1⟩
        exact False.elim (noTriangleFew t h b f q pos _ _ _ _ dl mass atom p wa
          ca cc cd _ _ _ hx hy hz xy yz zx)
      exact Or.inr (Or.inr (Or.inl (centralOfFew _ _ _ _ cf ac da)))
    exact Or.inr (Or.inl (centralOfFew _ _ _ _ ac (w.resolve_right cf) cf))
  exact Or.inr (Or.inr (Or.inr (centralOfFew _ _ _ _ (u.resolve_left ac) (v.resolve_right ac) ac)))
def doubleLoopFew (t h : Nat → V) (b : Times) (n : Nat) (l : Block) :=
  ∃ a c, l.Perm (a++c) ∧ simplePth t h a ∧ simplePth t h c ∧
    wtPth b a=n ∧ ∃ x, meetsFew t a c x ∧ ∀ y, meetsFew t a c y → x=y
def tripleLoopFew (t h : Nat → V) (b : Times) (n : Nat) (l : Block) :=
  ∃ a c d, l.Perm (a++c++d) ∧ simplePth t h a ∧ simplePth t h c ∧ simplePth t h d ∧
    wtPth b a=n ∧ wtPth b c=n ∧ wtPth b d=n ∧ shapesFew t a c d
theorem classifyFew [NeZero n] (t h : Nat → V) (b : Times) (f : V → Fin n) (q : respects t h (fun i => Fin.ofNat n (b i)) f) (pos : ∀ i, 0 < b i) (l u r : Block) (dl : l.Nodup) (mass : wtPth b l=3*n) (few : (familyFew b n l).length ≤ 3) (yes : ¬noTriplePth b n l) (part : l.Perm (u++r)) (wr : wtPth b r=0 ∨ wtPth b r=n) (bal : balanced t h u) (con : joined t h u) : (∃ a, u.Perm a ∧ simplePth t h a) ∨ doubleLoopFew t h b n u ∨ (r=[] ∧ tripleLoopFew t h b n u) := by
  obtain ⟨w,pw,tw⟩ := euler_tour _ _ _ bal con (t 0)
  obtain ⟨ws,pp,cy⟩ := cycle_decomposition _ _ _ _ tw
  have p := pw.trans pp
  have atom := tripleAtomicFew b l dl few yes
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have mu : wtPth b u + wtPth b r = 3*n := by
    rw [← appendPth]; exact (time_weight _ _ _ part.symm).trans mass
  have m : wtPth b ws.flatten=wtPth b u := time_weight _ _ _ p.symm
  have two (a c : Block) (pa : u.Perm (a++c)) (ca : simplePth t h a)
      (cc : simplePth t h c) (wa : wtPth b a=n) : doubleLoopFew t h b n u := by
    obtain ⟨x,hx⟩ := meetingPth _ _ _ con _ _ pa ca cc
    exact ⟨a,c,pa,ca,cc,wa,x,hx,fun y hy => singleMeetingFew _ _ _ _ q pos _ _ _ _ dl
      mass atom (part.trans (pa.append_right r)) wa ca.2.2 cc.2.2 x y hx hy⟩
  cases ws with
  | nil => change 0=wtPth b u at m; omega
  | cons a ws =>
    have ca : simplePth t h a := cy a (by simp)
    obtain ⟨la,ka⟩ := simpleMassPth _ _ _ _ q pos _ ca
    cases ws with
    | nil => exact Or.inl ⟨a,by simpa using p,ca⟩
    | cons c ws =>
      have cc : simplePth t h c := cy c (by simp)
      obtain ⟨lc,kc⟩ := simpleMassPth _ _ _ _ q pos _ cc
      cases ws with
      | nil =>
        simp only [List.flatten_cons,List.flatten_nil,List.append_nil,appendPth] at m p
        by_cases wa : wtPth b a=n
        · exact Or.inr (Or.inl (two a c p ca cc wa))
        exact Or.inr (Or.inl (two c a (p.trans List.perm_append_comm) cc ca (by omega)))
      | cons d ws =>
        have cd : simplePth t h d := cy d (by simp)
        have ld := (simpleMassPth _ _ _ _ q pos _ cd).1
        simp only [List.flatten_cons,appendPth] at m
        have er : r=[] := by
          apply Classical.byContradiction; intro e
          have := positivePth b pos r e
          omega
        have ew : ws=[] := by
          cases ws with
          | nil => rfl
          | cons j js =>
            have cj : simplePth t h j := cy j (by simp)
            have := (simpleMassPth _ _ _ _ q pos _ cj).1
            rw [List.flatten_cons,appendPth] at m
            omega
        subst ws r
        rw [List.append_nil] at part
        have pa : u.Perm (a++c++d) := by simpa [List.append_assoc] using p
        refine Or.inr (Or.inr ⟨rfl,a,c,d,pa,ca,cc,cd,by omega,by omega,by omega,?_⟩)
        apply threeShapesFew t h b f q pos l a c d dl mass few
          (fun g => by rw [flux_perm _ _ _ _ part]; exact bal g)
          (fun P hP => con P (fun i hi => hP _ (part.mem_iff.mpr hi)))
          (part.trans pa) (by omega) (by omega) (by omega) ca.2.2 cc.2.2 cd.2.2
theorem truncateFew (b : Times) (l : Block) (ps : PairsPth) (dl : l.Nodup) (mass : wtPth b l=3*n) (few : (familyFew b n l).length≤3) (q : l.Perm (leftPth ps++rightPth ps)) (red : redPth b n ps) (ne : ∀ a∈ps, a.1≠[]) : ps.length≤2 := by
  have w := powerPth b l ps dl mass q red ne _ (familyAllFew b n l dl)
  apply Classical.byContradiction; intro e
  have t := Nat.pow_le_pow_right (show 0<2 by decide)
    (show 2≤ps.length-1 by omega)
  omega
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
theorem crossingSumEqFew (n : Nat) (l : Block) (F : Blocks) : pairedSumFew n l F = basicPth n l (splitsFew l F) + crossingSumFew l F := by
  have g (ps : PairsPth) :
      tot (ps.map (legsFew l)) (fun p => signedWordsPth p.1 p.2) =
      tot ps (fun p => (factorial (insidePth p.1 p.2).length : Int) *
        factorial (outsidePth p.1 p.2).length * factorial (outsidePth p.2 p.1).length *
        factorial (outsidePth l (p.1++p.2)).length) := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rw [List.map_cons,tc,tc,ih]
      exact congrArg (· + _) (crossTermPth l p.1 p.2)
  unfold pairedSumFew crossingSumFew
  rw [g]
  have e := sumCodesPth n l (splitsFew l F) []
  simp only [tn,Int.add_zero] at e
  rw [e]
theorem zeroFew (b : Times) (n : Nat) (l : Block) (q : (familyFew b n l).length=0) : pairedSumFew n l (familyFew b n l) = factorial (l.length-1) := by
  rw [List.length_eq_zero_iff.mp q]
  simp [pairedSumFew,splitsFew,pairsFew,cycPth]
theorem oneFew [NeZero n] (b : Times) (l a : Block) (dl : l.Nodup) (mass : wtPth b l=3*n) (q : familyFew b n l = [a]) : pairedSumFew n l (familyFew b n l) = (factorial (l.length-1):Int) + ((n:Int)-(a.length:Int)*(↑(l.length-a.length) : Int)) * factorial (a.length-1) * factorial (l.length-a.length-1) := by
  have ma : a∈familyFew b n l := by simp [q]
  obtain ⟨sa,wa⟩ := (familyMemFew _ _ _ _).mp ma
  have p := splitPth l a dl (dl.sublist sa) sa.subset
  have r : wtPth b l=wtPth b (a++outsidePth l a) := time_weight _ _ _ p
  rw [appendPth] at r
  have s := p.length_eq
  rw [List.length_append] at s
  have m : (outsidePth l a).length=l.length-a.length := by omega
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have ha : 0<a.length := List.length_pos_iff.mpr (by rintro rfl; exact NeZero.ne n wa.symm)
  have hc : 0<l.length-a.length := by
    rw [← m]
    apply List.length_pos_iff.mpr
    intro e
    rw [e,show wtPth b []=0 from rfl] at r
    omega
  rw [crossingSumEqFew,q]
  simp only [basicPth,splitsFew,List.map_cons,List.map_nil,tc,tn,splitTermPth,crossingSumFew,
    pairsFew,List.nil_append,Int.add_zero,m,← slackCyclePth _ ha,← slackCyclePth _ hc,
    Int.natCast_mul,cycPth]
  grind
def centralCodesFew (a c d : Block) :=
  (wordsPth [a,c,d]).flatMap fun w => (List.range (a.length-1)).map (w,·)
def commonSumFew (a c d : Block) := tot (wordsPth [a,c,d]) (fun _ => (4:Int))
def centralSumFew (a c d : Block) := tot (centralCodesFew a c d) (fun _ => (1:Int))
def allThreeFew (a c d : Block) := commonSumFew a c d +
  centralSumFew a c d + centralSumFew c d a + centralSumFew d a c
theorem constFew {α : Type} (l : List α) (k : Int) : tot l (fun _ => k) = k*l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [tc,ih,List.length_cons,Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one,Int.add_comm]
theorem centralCountFew (a c d : Block) : (centralCodesFew a c d).length = factorial a.length * factorial c.length * factorial d.length * (a.length-1) := by
  rw [centralCodesFew,flatSizePth _ _ (a.length-1),wordsCountPth]
  · simp [weightPth,Nat.mul_assoc]
  intro w _
  simp
theorem centralUniqueFew (a c d : Block) (da : a.Nodup) (dc : c.Nodup) (dd : d.Nodup) : (centralCodesFew a c d).Nodup := by
  apply flatUniquePth _ _ (wordsUniquePth _ (by simp [da,dc,dd]))
  · intro i _
    exact injMapPth _ _ (by simp) List.nodup_range
  · intro i j z u v
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp u
    obtain ⟨y,_,e⟩ := List.mem_map.mp v
    exact (congrArg Prod.fst e).symm
theorem centralValueFew (a c d : Block) (ha : 0<a.length) : centralSumFew a c d = (factorial (a.length-1):Int) * a.length * ((a.length:Int)-1) * factorial c.length * factorial d.length := by
  rw [centralSumFew,constFew,centralCountFew,← slackCyclePth a.length ha,cycPth]
  simp only [Int.one_mul, Int.natCast_mul, Int.natCast_sub ha, Int.natCast_one]
  ac_rfl
theorem commonValueFew (a c d : Block) : commonSumFew a c d = 4 * (factorial a.length:Int) * factorial c.length * factorial d.length := by
  rw [commonSumFew,constFew,wordsCountPth]
  simp [weightPth,Int.mul_assoc]
theorem tripleValueFew (a c d : Block) (ha : 0<a.length) (hc : 0<c.length) (hd : 0<d.length) : allThreeFew a c d = ((a.length:Int)+c.length+d.length+1)*factorial a.length * factorial c.length * factorial d.length := by
  simp only [allThreeFew,commonValueFew,centralSumFew,constFew,centralCountFew,
    Int.natCast_mul, Int.natCast_sub ha,Int.natCast_sub hc,Int.natCast_sub hd,
    Int.natCast_one,Int.one_mul]
  grind
def cycleSumFew (l : Block) : Int := factorial (l.length-1)
def unionSumFew (a c : Block) := cycleSumFew (a++c) + signedWordsPth (a,c) []
theorem unionValueFew (a c : Block) : unionSumFew a c = (factorial (a.length+c.length-1):Int) - (factorial a.length:Int) * factorial c.length := by
  unfold unionSumFew cycleSumFew signedWordsPth
  rw [List.length_nil,Nat.zero_add,orderOnePth,List.length_append,Int.sub_eq_add_neg]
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
theorem polynomialValueFew (n : Nat) (l a c d : Block) (p : l.Perm (a++c++d)) (ha : 0<a.length) (hc : 0<c.length) (hd : 0<d.length) : polynomialFew n l a c d = basicPth n l [(a,c++d),(c,d++a),(d,a++c)] + extraFew n l.length a.length c.length d.length := by
  have e (u v : Block) : signedWordsPth (u,v) [] =
      -((factorial u.length:Int)*factorial v.length) := orderOnePth _ _
  have sz := p.length_eq
  simp only [List.length_append] at sz
  simp only [polynomialFew,unionSumFew,e,tripleValueFew a c d ha hc hd,
    basicPth,tc,tn,splitTermPth,cycleSumFew,cycPth,extraFew,sz,Int.natCast_add,
    ← slackCyclePth a.length ha,← slackCyclePth c.length hc,← slackCyclePth d.length hd,
    Int.natCast_mul]
  grind
theorem complementSizeFew (l a c d : Block) (dl : l.Nodup) (p : l.Perm (a++c++d)) : (outsidePth l a).length = (c++d).length := by
  rw [List.append_assoc] at p
  obtain ⟨da,_,_⟩ := List.nodup_append.mp (dl.perm p)
  have q := splitPth l a dl da (fun _ h => p.mem_iff.mpr (by simp [h]))
  have e := q.length_eq
  have r := p.length_eq
  rw [List.length_append] at e r
  omega
theorem tripleFormulaFew [NeZero n] (b : Times) (l a c d : Block) (dl : l.Nodup) (few : (familyFew b n l).length ≤ 3) (p : l.Perm (a++c++d)) (wa : wtPth b a=n) (wc : wtPth b c=n) (wd : wtPth b d=n) : polynomialFew n l a c d = basicPth n l (splitsFew l (familyFew b n l)) + extraFew n l.length a.length c.length d.length := by
  obtain ⟨x,y,z,r,px,py,pz⟩ := tripleFamilyFew b l a c d dl few p wa wc wd
  have ha : 0<a.length := List.length_pos_iff.mpr (by rintro rfl; exact NeZero.ne n wa.symm)
  have hc : 0<c.length := List.length_pos_iff.mpr (by rintro rfl; exact NeZero.ne n wc.symm)
  have hd : 0<d.length := List.length_pos_iff.mpr (by rintro rfl; exact NeZero.ne n wd.symm)
  rw [polynomialValueFew _ _ _ _ _ p ha hc hd]
  have u := p.trans ((px.append py).append pz)
  have v := rotateTripleFew _ _ _ _ u
  have w := rotateTripleFew _ _ _ _ v
  have rp : (splitsFew l (familyFew b n l)).Perm (splitsFew l [x,y,z]) := r.map _
  have e : basicPth n l (splitsFew l (familyFew b n l)) =
      basicPth n l (splitsFew l [x,y,z]) := by
    have h (g : PairPth → Int) (u v : PairsPth) (j : u.Perm v) : tot u g = tot v g := by
      induction j <;> simp_all only [tc] <;> omega
    unfold basicPth
    rw [h _ _ _ rp]
  rw [e]
  simp only [basicPth,splitsFew,List.map_cons,List.map_nil,tc,tn,splitTermPth,
    complementSizeFew _ _ _ _ dl u,complementSizeFew _ _ _ _ dl v,
    complementSizeFew _ _ _ _ dl w,List.length_append,px.length_eq,py.length_eq,pz.length_eq]
def lengthsFew : Times
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 4
  | 4 => 6
  | _ => 7
theorem exampleFew : familyFew lengthsFew 8 [0,1,2,3,4,5] = [[0,5],[1,4],[2,3]] ∧ basicPth 8 [0,1,2,3,4,5] (splitsFew [0,1,2,3,4,5] [[0,5],[1,4],[2,3]])=120 ∧ extraFew 8 6 2 2 2 = 24 ∧ polynomialFew 8 [0,1,2,3,4,5] [0,5] [1,4] [2,3] = 144 := by
  decide
def endsFew [NeZero n] (e : Fin n × Nat) := e.1 + Fin.ofNat n e.2
def pairFew (g f : Profile n) := S fun z => g z * f z
theorem pickFew (x : Fin n) (f : Profile n) : S (fun y => hit x y * f y) = f x := by
  have e (y) : hit x y=hit y x := by simp [hit,eq_comm]
  simp only [e,pick]
theorem pairStepFew (g f : Profile n) (x a : Fin n) : pairFew (stepD g a x) f = pairFew g f + (f x - f (x+a)) := by
  simp only [pairFew,stepD,Int.add_mul,Int.sub_mul,sadd,ssub,pickFew]
theorem balWitnessFew [NeZero n] (u : Block) (g : Profile n) (ok : Bal (u.map (Fin.ofNat n)) g ≠ 0) : ∃ w : Walks n, w.map Prod.snd = u ∧ ∀ f : Profile n, flux Prod.fst endsFew w f = -pairFew g f := by
  induction u generalizing g with
  | nil =>
    rw [List.map_nil,bal_nil] at ok
    split at ok
    · rename_i h
      exact ⟨[],rfl,fun f => by simp [flux,pairFew,h,scon]⟩
    contradiction
  | cons a u ih =>
    rw [List.map_cons,Bal] at ok
    have ex : ∃ x, Bal (u.map (Fin.ofNat n)) (stepD g (Fin.ofNat n a) x) ≠ 0 := by
      apply Classical.byContradiction; intro h
      have e (x) : Bal (u.map (Fin.ofNat n)) (stepD g (Fin.ofNat n a) x)=0 :=
        Classical.byContradiction fun p => h ⟨x,p⟩
      simp only [e,scon,Int.mul_zero] at ok
      contradiction
    obtain ⟨x,hx⟩ := ex
    obtain ⟨w,ew,hw⟩ := ih _ hx
    refine ⟨(x,a)::w,by simp [ew],?_⟩
    intro f
    have h := hw f
    rw [pairStepFew] at h
    change (f x - f (x+Fin.ofNat n a)) + flux Prod.fst endsFew w f = _
    omega
theorem firstHitFew {E : Type} (t h : E → V) (x y : V) (w : List E) (q : traceWalk t h x w y) : ∃ u v : List E, w=u++v ∧ traceWalk t h x u y ∧ ∀ i∈u, t i≠y := by
  induction w generalizing x with
  | nil => exact ⟨[],[],rfl,q,by simp⟩
  | cons i w ih =>
    by_cases e : x=y
    · exact ⟨[],i::w,rfl,e,by simp⟩
    rw [traceWalk] at q
    obtain ⟨u,v,r,hu,ne⟩ := ih _ q.2
    refine ⟨i::u,v,by simp [r],⟨q.1,hu⟩,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|m
    · rwa [← q.1]
    exact ne j m
def primitiveFew (n : Nat) (l : Block) :=
  ∀ a c : Block, l.Perm (a++c) → a≠[] → c≠[] → ¬n ∣ a.sum
theorem noForkFew [NeZero n] (a c : Nat) (u : Block) (prim : primitiveFew n (a::c::u)) : Bal (u.map (Fin.ofNat n)) (stepD (dif 0 (Fin.ofNat n a)) (Fin.ofNat n c) 0) = 0 := by
  apply Classical.byContradiction; intro e
  obtain ⟨w,ew,hw⟩ := balWitnessFew u _ e
  let l : Walks n := (0,c)::w
  have g (f : Profile n) : flux Prod.fst endsFew l f = f (Fin.ofNat n a)-f 0 := by
    have h := hw f
    rw [pairStepFew] at h
    have d : pairFew (dif (0:Fin n) (Fin.ofNat n a)) f = f 0 - f (Fin.ofNat n a) := by
      simp only [pairFew,dif,Int.sub_mul,ssub,pickFew]
    rw [d,Fin.zero_add] at h
    change (f 0-f (0+Fin.ofNat n c)) + flux Prod.fst endsFew w f = _
    rw [Fin.zero_add]; omega
  obtain ⟨r,s,p,hr⟩ := take_trail _ _ _ l (Nat.le_refl _) _ _ g
  obtain ⟨x,y,hxy,q,avoid⟩ := firstHitFew _ _ _ _ _ hr
  rw [hxy,List.append_assoc] at p
  have mc := p.mem_iff.mp (show ((0:Fin n),c)∈l by simp [l])
  have hne : y++s≠[] := by
    intro h
    rw [h,List.append_nil] at mc
    exact avoid _ mc rfl
  have hny : (y++s).map Prod.snd ≠ [] := by simpa using hne
  have tp := p.map Prod.snd
  simp only [l,List.map_cons,ew,List.map_append] at tp
  have path : traceWalk Prod.fst endsFew (0:Fin n) ((0,a)::x) 0 := by
    rw [traceWalk]
    exact ⟨rfl,by simpa [endsFew] using q⟩
  have gain := propagate Prod.fst endsFew (fun i => Fin.ofNat n i.2) id
    (fun _ => rfl) _ _ _ path
  have nz := (cycle_mod Prod.snd ((0,a)::x) (n:=n)).mp
    (by simpa using Eq.symm gain)
  apply prim (a::x.map Prod.snd) ((y++s).map Prod.snd) _ (by simp) hny nz
  rw [List.map_append]
  exact tp.cons a
theorem primitiveCountFew [NeZero n] (a : Nat) (u : Block) (div : n ∣ a+u.sum) (prim : primitiveFew n (a::u)) : Bal (u.map (Fin.ofNat n)) (dif 0 (Fin.ofNat n a)) = factorial u.length := by
  suffices ∀ k (a : Nat) (u : Block), u.length=k → n ∣ a+u.sum → primitiveFew n (a::u) →
      Bal (u.map (Fin.ofNat n)) (dif 0 (Fin.ofNat n a)) = factorial k from
    this _ a u rfl div prim
  clear a u div prim
  intro k
  induction k with
  | zero =>
    intro a u len div _
    have := List.length_eq_zero_iff.mp len
    subst u
    have e : Fin.ofNat n a = 0 := Fin.ext (Nat.dvd_iff_mod_eq_zero.mp (by simpa using div))
    simp [bal_nil,e,dif,factorial]
  | succ k ih =>
    intro a u len div prim
    have nz : Fin.ofNat n a ≠ 0 := by
      intro h
      apply prim [a] u (.refl _) (by simp) (by intro e; simp [e] at len)
      rw [List.sum_singleton,Nat.dvd_iff_mod_eq_zero]
      exact congrArg Fin.val h
    have h := dBal_remove u (dif 0 (Fin.ofNat n a))
    rw [dif_at nz,Int.one_mul] at h
    rw [h,dRemove_const _ _ (factorial k),factorial,len,Int.natCast_mul]
    intro c s p
    have pr : primitiveFew n (a::c::s) :=
      fun x y px => prim x y ((p.cons a).trans px)
    rw [diffB,noForkFew _ _ _ pr,Int.sub_zero,bal_in,mod_addD]
    have ls := p.length_eq
    rw [List.length_cons] at ls
    rw [p.sum_nat,List.sum_cons,← Nat.add_assoc] at div
    apply ih _ _ (by omega) div
    intro x y px nx ny bad
    have mem := px.mem_iff.mp (show a+c ∈ (a+c)::s by simp)
    rcases List.mem_append.mp mem with ax|ay
    · have q := List.perm_cons_erase ax
      have r := (px.trans (q.append_right y)).cons_inv
      apply pr (a::c::x.erase (a+c)) y ((r.cons c).cons a) (by simp) ny
      rw [q.sum_nat,List.sum_cons,Nat.add_assoc] at bad
      exact bad
    · have q := List.perm_cons_erase ay
      have r := (px.trans ((q.append_left x).trans List.perm_middle)).cons_inv
      exact pr x (a::c::y.erase (a+c)) (((r.cons c).cons a).trans
        ((List.perm_middle.symm.cons a).trans List.perm_middle.symm)) nx (by simp) bad
theorem sumMemberFew (b : Times) (n : Nat) (l : Block) (dl : l.Nodup) (z : familyFew b n l=[]) (u v : Block) (p : (l.map b).Perm (u++v)) : u.sum ≠ n := by
  intro wn
  obtain ⟨s,ps,es⟩ := perm_liftD _ _ _ p
  let a := s.take u.length
  have da : a.Nodup := (dl.perm ps.symm).sublist (List.take_sublist _ _)
  have ha : a ⊆ l := fun _ h => ps.mem_iff.mp (List.mem_of_mem_take h)
  have eq : a.map b=u := by
    unfold a
    rw [List.map_take,es,List.take_left]
  have wt : wtPth b a=n := by rw [wtPth,eq,wn]
  obtain ⟨x,hx,_⟩ := familyAllFew b n l dl a da ha wt
  simp [z] at hx
theorem emptyPrimitiveFew [NeZero n] (b : Times) (l : Block) (dl : l.Nodup) (pos : ∀ i∈l, 0<b i) (mass : wtPth b l=3*n) (z : familyFew b n l=[]) : primitiveFew n (l.map b) := by
  intro u v p nu nv div
  have e := p.sum_nat
  rw [List.sum_append] at e
  unfold wtPth at mass
  have plus (x : Block) (ne : x≠[]) (hx : x ⊆ l.map b) : 0<x.sum := by
    cases x with
    | nil => contradiction
    | cons i x =>
      obtain ⟨j,hj,g⟩ := List.mem_map.mp (hx (show i∈i::x by simp))
      rw [List.sum_cons,← g]
      exact Nat.lt_of_lt_of_le (pos j hj) (Nat.le_add_right _ _)
  have hu := plus u nu (fun _ h => p.mem_iff.mpr (by simp [h]))
  have hv := plus v nv (fun _ h => p.mem_iff.mpr (by simp [h]))
  have no := sumMemberFew b n l dl z _ _ p
  have no' := sumMemberFew b n l dl z _ _ (p.trans List.perm_append_comm)
  obtain ⟨k,hk⟩ := div
  have lt : k<3 := by
    apply Classical.byContradiction; intro h
    have r := Nat.mul_le_mul_left n (show 3≤k by omega)
    rw [Nat.mul_comm n 3] at r
    omega
  rcases (show k=0 ∨ k=1 ∨ k=2 from by omega) with rfl|rfl|rfl <;>
    simp only [Nat.mul_zero,Nat.mul_one,Nat.mul_two] at hk <;> omega
theorem placementsZeroFew [NeZero n] (b : Times) (l : Block) (dl : l.Nodup) (pos : ∀ i∈l, 0<b i) (a : Nat) (as : Block) (labels : l.map b=(a::as)++[n-1]) (m : a+as.sum=2*n+1) (zero : (familyFew b n l).length=0) : placements as (arc (0:Fin n) a) = factorial (as.length+1) := by
  have mn := Nat.pos_of_ne_zero (NeZero.ne n)
  have mass3 : wtPth b l=3*n := by
    rw [wtPth,labels,List.sum_append,List.sum_cons,List.sum_singleton]
    omega
  have prim := emptyPrimitiveFew b l dl pos mass3 (List.length_eq_zero_iff.mp zero)
  rw [labels,List.cons_append] at prim
  have div : n ∣ a+(as++[n-1]).sum := by
    rw [List.sum_append,List.sum_singleton,show a+(as.sum+(n-1))=3*n by omega]
    exact Nat.dvd_mul_left _ _
  have e : D (arc (0:Fin n) a) = dif 0 (Fin.ofNat n a) := by
    funext v
    rw [darc,dif,Fin.zero_add]
  rw [cover_balance _ _ (by rw [mass]; omega),e]
  simpa using primitiveCountFew a _ div prim
def atomFew (b : Times) (n : Nat) (l a : Block) :=
  n ∣ wtPth b a ∧ ∀ u : Block, u.Nodup → u ⊆ l → n ∣ wtPth b u →
    ∀ i∈a, i∈u → a ⊆ u
theorem restrictFew (b : Times) (n : Nat) (l a r c : Block) (h : atomFew b n l a) (sub : r ⊆ l) (p : a.Perm c) : atomFew b n r c := by
  have e : wtPth b a=wtPth b c := time_weight _ _ _ p
  refine ⟨e ▸ h.1,?_⟩
  intro u d g w i hi h' j hj
  exact h.2 _ d (g.trans sub) w _ (p.mem_iff.mpr hi) h' (p.mem_iff.mpr hj)
theorem atomPrimitiveFew (b : Times) (n : Nat) (l a : Block) (h : atomFew b n l a) (sub : a ⊆ l) (d : a.Nodup) : primitiveFew n (a.map b) := by
  intro u v p _ nv w
  obtain ⟨s,ps,es⟩ := perm_liftD _ _ _ p
  let r := s.take u.length
  have dr : r.Nodup := (d.perm ps.symm).sublist (List.take_sublist _ _)
  have hr : r ⊆ a := fun _ h => ps.mem_iff.mp (List.mem_of_mem_take h)
  have eq : r.map b=u := by
    unfold r
    rw [List.map_take,es,List.take_left]
  have wt : n ∣ wtPth b r := by rw [wtPth,eq]; exact w
  have nr : r≠[] := by intro e; rw [e] at eq; exact ‹u≠[]› eq.symm
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ nr
  have sz := (extPth _ _ d dr (fun j => ⟨fun g => h.2 r dr (hr.trans sub) wt i
    (hr hi) hi g,fun g => hr g⟩)).length_eq
  have s₁ := p.length_eq
  have s₂ := congrArg List.length eq
  simp only [List.length_map,List.length_append] at s₁ s₂
  exact nv (List.length_eq_zero_iff.mp (by omega))
def combineFew (b : Times) (i j : Nat) : Times := fun x =>
  if x=i then b i+b j else b x
theorem sameWeightFew (b : Times) (i j : Nat) (s : Block) (e : i∉s) : wtPth (combineFew b i j) s=wtPth b s := by
  have p : s.map (combineFew b i j) = s.map b :=
    List.map_congr_left fun k hk => by
      have ne : k≠i := fun a => e (a ▸ hk)
      simp [combineFew,ne]
  rw [wtPth,p]; rfl
theorem mergeWeightFew (b : Times) (i j : Nat) (s : Block) (e : i∉s) : wtPth (combineFew b i j) (i::s)=wtPth b (i::j::s) := by
  change combineFew b i j i + wtPth (combineFew b i j) s=b i+(b j+wtPth b s)
  rw [sameWeightFew _ _ _ _ e]
  simp [combineFew,Nat.add_assoc]
theorem pullFew (b : Times) (n i j : Nat) (s u : Block) (d : (i::j::s).Nodup) (du : u.Nodup) (hu : u ⊆ i::s) (wu : n ∣ wtPth (combineFew b i j) u) : ∃ v : Block, v.Nodup ∧ v ⊆ i::j::s ∧ n ∣ wtPth b v ∧ (∀ x, x≠j → (x∈v ↔ x∈u)) ∧ (j∈v ↔ i∈u) := by
  simp only [List.nodup_cons,List.mem_cons,not_or] at d
  have nj : j∉u := fun h => (List.mem_cons.mp (hu h)).elim
    (fun e => d.1.1 e.symm) d.2.1
  by_cases mi : i∈u
  · have p := List.perm_cons_erase mi
    have no := (List.nodup_cons.mp (du.perm p)).1
    have g : wtPth (combineFew b i j) u=wtPth (combineFew b i j) (i::u.erase i) :=
      time_weight _ _ _ p
    rw [g,mergeWeightFew _ _ _ _ no] at wu
    have r : wtPth b (j::u)=wtPth b (i::j::u.erase i) :=
      time_weight _ _ _ ((p.cons j).trans (.swap _ _ _))
    refine ⟨j::u,List.nodup_cons.mpr ⟨nj,du⟩,?_,by rwa [r],?_,by simp [mi]⟩
    · intro x hx
      rcases List.mem_cons.mp hx with e|e
      · simp [e]
      have := hu e
      simp at this ⊢
      grind
    intro x hx; simp [hx]
  · rw [sameWeightFew _ _ _ _ mi] at wu
    refine ⟨u,du,?_,wu,fun _ _ => Iff.rfl,by simp [nj,mi]⟩
    intro x hx; have := hu hx
    simp at this ⊢
    grind
theorem stayFew (b : Times) (n i j : Nat) (s c : Block) (d : (i::j::s).Nodup) (h : atomFew b n (i::j::s) c) (sub : c ⊆ s) : atomFew (combineFew b i j) n (i::s) c := by
  obtain ⟨x,y⟩ := List.nodup_cons.mp d
  have no : i∉c := fun e => x (by simp [sub e])
  have ne (k) (hk : k∈c) : k≠j := fun e => (List.nodup_cons.mp y).1 (e ▸ sub hk)
  refine ⟨by rw [sameWeightFew _ _ _ _ no]; exact h.1,?_⟩
  intro u du hu wu k hk ku a ha
  obtain ⟨v,dv,hv,wv,g,_⟩ := pullFew _ _ _ _ _ _ d du hu wu
  exact (g a (ne a ha)).mp (h.2 _ dv hv wv k hk ((g k (ne k hk)).mpr ku) ha)
theorem fuseFew (b : Times) (n i j : Nat) (s a c : Block) (d : (i::j::s).Nodup) (sub : a++c ⊆ s) (h : atomFew b n (i::j::s) (i::a)) (k : atomFew b n (i::j::s) (j::c)) : atomFew (combineFew b i j) n (i::s) (i::(a++c)) := by
  have no : i∉a++c := fun e => (List.nodup_cons.mp d).1 (by simp [sub e])
  have ni : i≠j := fun e => (List.nodup_cons.mp d).1 (by simp [e])
  refine ⟨?_,?_⟩
  · have p : (i::j::(a++c)).Perm ((i::a)++(j::c)) := (List.perm_middle.symm.cons i)
    have g : wtPth b (i::j::(a++c))=wtPth b ((i::a)++(j::c)) := time_weight _ _ _ p
    rw [mergeWeightFew _ _ _ _ no,g,appendPth]
    exact Nat.dvd_add h.1 k.1
  intro u du hu wu x hx xu
  obtain ⟨v,dv,hv,wv,g,r⟩ := pullFew _ _ _ _ _ _ d du hu wu
  have ne (y) (hy : y∈a++c) : y≠j := fun e => (List.nodup_cons.mp
    (List.nodup_cons.mp d).2).1 (e ▸ sub hy)
  have im : i∈u := by
    rcases List.mem_cons.mp hx with e|e
    · exact e ▸ xu
    have xv := (g _ (ne _ e)).mpr xu
    rcases List.mem_append.mp e with m|m
    · exact (g i ni).mp (h.2 _ dv hv wv x (by simp [m]) xv (by simp))
    exact r.mp (k.2 _ dv hv wv x (by simp [m]) xv (by simp))
  intro y hy
  rcases List.mem_cons.mp hy with e|e
  · exact e.symm ▸ im
  apply (g y (ne _ e)).mp
  rcases List.mem_append.mp e with m|m
  · exact h.2 _ dv hv wv i (by simp) ((g i ni).mpr im) (by simp [m])
  exact k.2 _ dv hv wv j (by simp) (r.mpr im) (by simp [m])
theorem shrinkFew (b : Times) (n i j : Nat) (s a : Block) (d : (i::j::s).Nodup) (sub : a ⊆ s) (h : atomFew b n (i::j::s) (i::j::a)) : atomFew (combineFew b i j) n (i::s) (i::a) := by
  have no : i∉a := fun e => (List.nodup_cons.mp d).1 (by simp [sub e])
  have ne (x) (hx : x∈i::a) : x≠j := by
    intro g; subst x
    rcases List.mem_cons.mp hx with e|e
    · exact (List.nodup_cons.mp d).1 (by simp [e])
    exact (List.nodup_cons.mp (List.nodup_cons.mp d).2).1 (sub e)
  have incl : i::a ⊆ i::j::a := by intro x hx; simp at hx ⊢; grind
  refine ⟨by rw [mergeWeightFew _ _ _ _ no]; exact h.1,?_⟩
  intro u du hu wu k hk ku x hx
  obtain ⟨v,dv,hv,wv,g,_⟩ := pullFew _ _ _ _ _ _ d du hu wu
  exact (g x (ne x hx)).mp (h.2 _ dv hv wv k (incl hk) ((g k (ne _ hk)).mpr ku) (incl hx))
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
theorem fluxFew (b : Times) (s : Block) (x : DStarts n) (g : Profile n) : pairFew (dFlux b s x) g = flux x (dEnd b x) s g := by
  induction s with
  | nil => simp [flux,pairFew,dFlux,scon]
  | cons a s ih =>
    unfold pairFew dFlux flux at *
    simp only [tc,Int.add_mul,Int.sub_mul,sadd,ssub,pickFew] at ih ⊢
    rw [ih]
theorem validFluxFew (b : Times) (i : Nat) (s : Block) (x : DStarts n) : validFew b s (difFew n b i) x ↔ ∀ f, flux x (dEnd b x) s f=f (Fin.ofNat n (b i))-f 0 := by
  constructor
  · intro h f
    have e : dFlux b s x = fun z => hit (Fin.ofNat n (b i)) z - hit 0 z := by
      funext z
      have := h z
      unfold difFew dif at this
      omega
    rw [← fluxFew,e]
    simp only [pairFew,Int.sub_mul,ssub,pickFew]
  intro h z
  have g := h (fun y => hit y z)
  change dFlux b s x z=hit (Fin.ofNat n (b i)) z-hit 0 z at g
  unfold difFew dif
  omega
theorem tiedFew (b : Times) (i j : Nat) (s : Block) (x : DStarts n) (d : (i::j::s).Nodup) (ok : validFew b s (stepD (difFew n b i) (Fin.ofNat n (b j)) 0) x) : ∃ u v : Block, s.Perm (u++v) ∧ n ∣ wtPth b (i::u) ∧ validFew b u (difFew n b i) x ∧ validFew b v (difFew n b j) x := by
  obtain ⟨ni,ds⟩ := List.nodup_cons.mp d
  obtain ⟨nj,_⟩ := List.nodup_cons.mp ds
  let y := dUpd j (0:Fin n) x
  have e : validFew b (j::s) (difFew n b i) y := by
    intro z
    rw [dFlux_cons _ _ _ nj]
    have := ok z
    unfold stepD at this
    omega
  obtain ⟨r,t,p,tr⟩ := take_trail _ _ _ _ (Nat.le_refl _)
    _ _ ((validFluxFew _ _ _ _).mp e)
  obtain ⟨u,w,g,q,avoid⟩ := firstHitFew _ _ _ _ _ tr
  rw [g,List.append_assoc] at p
  have ju : j∉u := fun h => avoid j h (by simp [y,dUpd])
  have jp := p.mem_iff.mp (show j∈j::s by simp)
  have jt := (List.mem_append.mp jp).resolve_left ju
  have r' := p.trans ((List.perm_cons_erase jt).append_left u)
  have p' := (r'.trans List.perm_middle).cons_inv
  let v := (w++t).erase j
  have tx : traceWalk x (dEnd b x) (Fin.ofNat n (b i)) u 0 := by
    apply keepTracePth _ _ _ _ _ _ _ q
    intro k hk
    have ne : k≠j := fun e => ju (e ▸ hk)
    simp [dEnd,y,dUpd,ne]
  have hu : validFew b u (difFew n b i) x := (validFluxFew _ _ _ _).mpr
    (fun f => flux_trace _ _ _ _ _ _ tx)
  have nu : i∉u := fun h => ni (p.mem_iff.mpr (by simp [h]))
  have div : n ∣ wtPth b (i::u) := by
    apply dSum_mod _ _ (dUpd i (0:Fin n) x)
    apply (dFlux_zero _ _ _).mp
    intro z
    rw [dFlux_cons _ _ _ nu,Fin.zero_add]
    exact hu z
  refine ⟨u,v,p',div,hu,?_⟩
  intro z
  have eq : dFlux b s x z=dFlux b u x z+dFlux b v x z := by
    unfold dFlux
    have perm (l k : Block) (h : l.Perm k) (f : Nat → Int) : tot l f=tot k f := by
      induction h <;> simp_all only [tc] <;> omega
    rw [perm _ _ p']
    simp [tot,v]
  have hy := ok z
  have hz := hu z
  simp only [stepD,Fin.zero_add,difFew,dif] at hy hz ⊢
  omega
theorem forcedFew (b : Times) (i j : Nat) (s : Block) (x : DStarts n) (d : (i::j::s).Nodup) (ok : validFew b s (stepD (difFew n b i) (Fin.ofNat n (b j)) 0) x) (a : Block) (at₁ : atomFew b n (i::j::s) a) (ia : i∈a) (ja : j∈a) : False := by
  obtain ⟨u,v,p,w,_⟩ := tiedFew _ _ _ _ _ d ok
  have p' : (i::j::s).Perm ((i::u)++(j::v)) :=
    ((p.cons j).trans List.perm_middle.symm).cons i
  obtain ⟨du,_,dis⟩ := List.nodup_append.mp (d.perm p')
  have inc : i::u ⊆ i::j::s := fun _ h => p'.mem_iff.mpr (List.mem_append.mpr (Or.inl h))
  exact dis j (at₁.2 _ du inc w i ia (by simp) ja) j (by simp) rfl
theorem validPermFew (b : Times) (x : DStarts n) (s t : Block) (p : s.Perm t) (f : Profile n) : validFew b s f x ↔ validFew b t f x := by
  have e (z) : dFlux b s x z=dFlux b t x z := by
    unfold dFlux
    induction p <;> simp_all only [tc] <;> omega
  simp only [validFew,e]
theorem appFluxFew (b : Times) (x : DStarts n) (s t : Block) (z : Fin n) : dFlux b (s++t) x z = dFlux b s x z+dFlux b t x z := by simp [dFlux,tot]
theorem eitherFew (b : Times) (i j : Nat) (a c r : Block) (x : DStarts n) (d : (i::j::(a++c++r)).Nodup) (A : atomFew b n (i::j::(a++c++r)) (i::a)) (C : atomFew b n (i::j::(a++c++r)) (j::c)) (R : atomFew b n (i::j::(a++c++r)) r) (ok : validFew b (a++c++r) (stepD (difFew n b i) (Fin.ofNat n (b j)) 0) x) : validFew b a (difFew n b i) x ∨ validFew b c (difFew n b j) x := by
  obtain ⟨u,v,p,w,hu,hv⟩ := tiedFew _ _ _ _ _ d ok
  have p' : (i::j::(a++c++r)).Perm ((i::u)++(j::v)) :=
    ((p.cons j).trans List.perm_middle.symm).cons i
  obtain ⟨du,dv,dis⟩ := List.nodup_append.mp (d.perm p')
  have inc : i::u ⊆ i::j::(a++c++r) := fun _ h =>
    p'.mem_iff.mpr (List.mem_append.mpr (Or.inl h))
  have g := A.2 _ du inc w i (by simp) (by simp)
  have h (k) (m : k∈j::c) (l : k∈i::u) : False :=
    dis j (C.2 _ du inc w _ m l (by simp)) j (by simp) rfl
  have y : (i::j::(a++c++r)).Perm (((i::a)++(j::c))++r) := by
    simp only [List.cons_append,List.append_assoc]
    exact (List.perm_middle.symm.cons i)
  obtain ⟨dc,dr,er⟩ := List.nodup_append.mp (d.perm y)
  obtain ⟨da,db,ea⟩ := List.nodup_append.mp dc
  have mem (k) := ((p'.symm.trans y).mem_iff (a:=k))
  simp only [List.mem_append] at mem
  by_cases mr : ∃ k∈r, k∈i::u
  · obtain ⟨k,hk,kk⟩ := mr
    have m := R.2 _ du inc w _ hk kk
    have eq : (j::v).Perm (j::c) := by
      apply extPth _ _ dv db
      intro z
      constructor
      · intro hz
        rcases (mem z).mp (Or.inr hz) with (l|l)|l
        · exact False.elim (dis z (g l) z hz rfl)
        · exact l
        exact False.elim (dis z (m l) z hz rfl)
      intro hz
      exact ((mem z).mpr (Or.inl (Or.inr hz))).resolve_left (h _ hz)
    exact Or.inr ((validPermFew b x v c eq.cons_inv _).mp hv)
  have eq : (i::u).Perm (i::a) := by
    apply extPth _ _ du da
    intro z
    refine ⟨?_,fun hz => g hz⟩
    intro hz
    rcases (mem z).mp (Or.inl hz) with (l|l)|l
    · exact l
    · exact False.elim (h _ l hz)
    exact False.elim (mr ⟨_,l,hz⟩)
  exact Or.inl ((validPermFew b x u a eq.cons_inv _).mp hu)
open scoped Classical in
noncomputable def flagFew (b : Times) (s : Block) (f : Profile n) (x : DStarts n) : Int :=
  if validFew b s f x then 1 else 0
theorem flagDepFew (b : Times) (s : Block) (f : Profile n) : dDepends s (flagFew b s f) := by
  intro x y eq
  have e (z) : dFlux b s x z=dFlux b s y z := by
    apply dTot_congr
    intro i hi
    simp [dEnd,eq i hi]
  have h : validFew b s f x ↔ validFew b s f y := by simp only [validFew,e]
  by_cases g : validFew b s f y <;> simp [flagFew,h,g]
theorem integralFew (b : Times) (s : Block) (d : s.Nodup) (f : Profile n) : dFree n s (flagFew b s f)=Bal (labelFew n b s) f := by
  classical
  rw [labelFew,dBal_free _ _ d]
  congr 1
  funext x
  unfold flagFew validFew
  split <;> rfl
theorem zeroForkFew (b : Times) (i j : Nat) (s a : Block) (d : (i::j::s).Nodup) (at₁ : atomFew b n (i::j::s) a) (ia : i∈a) (ja : j∈a) : forkFew n b i j s=0 := by
  have nd := (List.nodup_cons.mp (List.nodup_cons.mp d).2).2
  unfold forkFew
  rw [← integralFew b s nd]
  suffices flagFew b s (stepD (difFew n b i) (Fin.ofNat n (b j)) 0) =
      (fun _ => 0) from by rw [this,dFree_zero]
  funext x
  have no := fun h => forcedFew b i j s x d h a at₁ ia ja
  simp [flagFew]
  exact no
theorem productFew (b : Times) (a c : Block) (d : (a++c).Nodup) (f g : Profile n) : dFree n (a++c) (fun x => flagFew b a f x * flagFew b c g x) = Bal (labelFew n b a) f * Bal (labelFew n b c) g := by
  obtain ⟨da,dc,dis⟩ := List.nodup_append.mp d
  rw [dFree_pair _ _ (fun i hi k => dis i k i hi rfl) _ _
    (flagDepFew _ _ _) (flagDepFew _ _ _),integralFew _ _ da,integralFew _ _ dc]
theorem twoForkFew (b : Times) (i j : Nat) (a c : Block) (d : (i::j::(a++c)).Nodup) (A : atomFew b n (i::j::(a++c)) (i::a)) (C : atomFew b n (i::j::(a++c)) (j::c)) : forkFew n b i j (a++c)=anchorFew n b i a*anchorFew n b j c := by
  have nd := (List.nodup_cons.mp (List.nodup_cons.mp d).2).2
  unfold forkFew anchorFew
  rw [← integralFew _ _ nd,← productFew _ _ _ nd]
  congr 1
  funext x
  have e : validFew b (a++c) (stepD (difFew n b i) (Fin.ofNat n (b j)) 0) x ↔
      validFew b a (difFew n b i) x ∧ validFew b c (difFew n b j) x := by
    constructor
    · intro ok
      have R : atomFew b n (i::j::(a++c)) [] := ⟨Nat.dvd_zero _,by simp⟩
      have g := eitherFew b i j a c [] x (by simpa using d)
        (by simpa using A) (by simpa using C) (by simpa using R) (by simpa using ok)
      simp only [validFew,appFluxFew,stepD,difFew,dif,Fin.zero_add] at g ok ⊢
      rcases g with h|h
      · exact ⟨h,fun z => by have := h z; have := ok z; omega⟩
      exact ⟨fun z => by have := h z; have := ok z; omega,h⟩
    rintro ⟨a,c⟩ z
    have ha := a z
    have hc := c z
    simp only [appFluxFew,stepD,difFew,dif,Fin.zero_add] at ha hc ⊢
    omega
  simp only [flagFew,e]
  grind
theorem threeForkFew (b : Times) (i j : Nat) (a c r : Block) (d : (i::j::(a++c++r)).Nodup) (A : atomFew b n (i::j::(a++c++r)) (i::a)) (C : atomFew b n (i::j::(a++c++r)) (j::c)) (R : atomFew b n (i::j::(a++c++r)) r) : forkFew n b i j (a++c++r)=anchorFew n b i a*anchorFew n b j (c++r) + anchorFew n b j c*anchorFew n b i (a++r) - anchorFew n b i a*anchorFew n b j c*freeFew n b r := by
  let f := difFew n b i
  let g := difFew n b j
  let t := stepD f (Fin.ofNat n (b j)) 0
  have nd := (List.nodup_cons.mp (List.nodup_cons.mp d).2).2
  have pa : (a++c++r).Perm (a++(c++r)) := by simp
  have pc : (a++c++r).Perm (c++(a++r)) := by
    rw [List.append_assoc]; exact List.perm_append_comm_assoc _ _ _
  let F := flagFew b a f
  let G := flagFew b c g
  let H := flagFew b r (fun _ : Fin n => (0:Int))
  have eq : (fun x => flagFew b (a++c++r) t x + (F x*G x)*H x) =
      (fun x => F x * flagFew b (c++r) g x + G x * flagFew b (a++r) f x) := by
    funext x
    have either := eitherFew b i j a c r x d A C R
    have ev : validFew b (a++c++r) t x ↔
        (validFew b a f x ∧ validFew b (c++r) g x) ∨
        (validFew b c g x ∧ validFew b (a++r) f x) := by
      constructor
      · intro ok
        have k := either ok
        simp only [validFew,appFluxFew,t,f,g,stepD,difFew,dif,Fin.zero_add] at k ok ⊢
        rcases k with h|h
        · exact Or.inl ⟨h,fun z => by have := ok z; have := h z; omega⟩
        exact Or.inr ⟨h,fun z => by have := ok z; have := h z; omega⟩
      simp only [validFew,appFluxFew,t,f,g,stepD,difFew,dif,Fin.zero_add]
      rintro (⟨p,q⟩|⟨p,q⟩) z <;> have := p z <;> have := q z <;> omega
    have both : (validFew b a f x ∧ validFew b (c++r) g x) ∧
        (validFew b c g x ∧ validFew b (a++r) f x) ↔
        validFew b a f x ∧ validFew b c g x ∧ validFew b r (fun _ => 0) x := by
      simp only [validFew,appFluxFew]
      constructor
      · rintro ⟨⟨p,q⟩,w,h⟩
        exact ⟨p,w,fun z => by have := p z; have := h z; omega⟩
      rintro ⟨p,q,w⟩
      exact ⟨⟨p,fun z => by have := q z; have := w z; omega⟩,
        q,fun z => by have := p z; have := w z; omega⟩
    dsimp only [F,G,H,flagFew]
    clear either
    grind
  obtain ⟨dac,dr,dis⟩ := List.nodup_append.mp nd
  have dep : dDepends (a++c) (fun x => F x*G x) := by
    intro x y e
    dsimp only [F,G]
    rw [flagDepFew b a f x y (fun i hi => e i (by simp [hi])),
      flagDepFew b c g x y (fun i hi => e i (by simp [hi]))]
  have val := congrArg (dFree n (a++c++r)) eq
  rw [dFree_add,dFree_add,dFree_pair _ _ (fun i hi h => dis i h i hi rfl)
    (fun x => F x*G x) H dep (flagDepFew _ _ _)] at val
  dsimp only [F,G,H] at val
  rw [integralFew _ _ nd,productFew _ _ _ dac,integralFew _ _ dr,
      dFree_perm _ _ pa (fun x => flagFew b a f x * _),
      dFree_perm _ _ pc (fun x => flagFew b c g x * _),
      productFew _ _ _ (nd.perm pa),productFew _ _ _ (nd.perm pc)] at val
  unfold forkFew anchorFew freeFew difFew
  dsimp only [t,f,g,difFew] at val
  omega
omit [NeZero n] in
theorem balPermFew (s t : List (Fin n)) (p : s.Perm t) (f : Profile n) : Bal s f=Bal t f := by
  induction p generalizing f with
  | nil => rfl
  | cons i _ ih => simp only [Bal,ih]
  | trans _ _ a c => rw [a,c]
  | swap i j s =>
    rw [Bal,Bal]
    simp only [Bal,step_comm f j i]
    exact sum_swap _
theorem freePermFew (b : Times) (s t : Block) (p : s.Perm t) :
    freeFew n b s=freeFew n b t := balPermFew _ _ (p.map _) _
theorem freeAnchorFew (b : Times) (i : Nat) (s : Block) : freeFew n b (i::s)=(n:Int)*anchorFew n b i s := by
  have e : (fun _ : Fin n => (0:Int))=dif 0 0 := by funext i; simp [dif]
  unfold freeFew labelFew
  rw [e,List.map_cons,bal_flat]
  rfl
theorem atomAnchorFew (b : Times) (l : Block) (i : Nat) (s : Block) (A : atomFew b n l (i::s)) (d : (i::s).Nodup) (sub : i::s ⊆ l) : anchorFew n b i s=factorial s.length := by
  have h := primitiveCountFew (n:=n) (b i) (s.map b) A.1 (atomPrimitiveFew _ _ _ _ A sub d)
  simpa [anchorFew,labelFew,difFew,Function.comp_def] using h
theorem atomFreeFew (b : Times) (l a : Block) (A : atomFew b n l a) (d : a.Nodup) (sub : a ⊆ l) (ne : a≠[]) : freeFew n b a=(n:Int)*cycPth a.length := by
  cases a with
  | nil => contradiction
  | cons i s =>
    rw [freeAnchorFew,atomAnchorFew _ _ _ _ A d sub]
    rfl
def branchFew (n : Nat) [NeZero n] (b : Times) (i j : Nat) (s : Block) :=
  diffB (labelFew n b s) (difFew n b i) (Fin.ofNat n (b j))
theorem branchEvalFew (b : Times) (i j : Nat) (s : Block) (d : (i::j::s).Nodup) : branchFew n b i j s=anchorFew n (combineFew b i j) i s-forkFew n b i j s := by
  have e : labelFew n b s=labelFew n (combineFew b i j) s := by
    apply List.map_congr_left
    intro k hk
    have ne : k≠i := by
      intro g; subst k; exact (List.nodup_cons.mp d).1 (by simp [hk])
    simp [combineFew,ne]
  unfold branchFew diffB anchorFew forkFew difFew
  rw [bal_in,mod_addD,show combineFew b i j i=b i+b j by simp [combineFew],e]
theorem removeMapFew (u : Block) (b : Times) (f : Nat → Block → Int) : dRemove (u.map b) f=dRemove u (fun i s => f (b i) (s.map b)) := by
  induction u generalizing f with
  | nil => rfl
  | cons i u ih =>
    rw [List.map_cons,dRemove,dRemove,ih]
    rfl
theorem removeAppFew (a c : Block) (f : Nat → Block → Int) : dRemove (a++c) f=dRemove a (fun i s => f i (s++c)) + dRemove c (fun i s => f i (a++s)) := by
  induction a generalizing f with
  | nil => simp [dRemove]
  | cons i a ih =>
    rw [List.cons_append,dRemove,dRemove,ih]
    simp only [List.cons_append,Int.add_assoc]
theorem recurrenceFew (b : Times) (i : Nat) (u : Block) (nz : ¬ n ∣ b i) : anchorFew n b i u=dRemove u (branchFew n b i) := by
  have e : Fin.ofNat n (b i)≠0 := fun h => nz
    (Nat.dvd_iff_mod_eq_zero.mpr (congrArg Fin.val h))
  have h := dBal_remove (u.map b) (dif 0 (Fin.ofNat n (b i)))
  rw [dif_at e,Int.one_mul,removeMapFew] at h
  simp only [List.map_map] at h
  exact h
omit [NeZero n] in
theorem headNonzeroFew (b : Times) (i : Nat) (s t : Block) (d : (i::(s++t)).Nodup) (A : atomFew b n (i::(s++t)) (i::s)) (ne : s≠[]) : ¬ n ∣ b i := by
  intro h
  have e := A.2 [i] (by simp) (by simp) (by simpa [wtPth] using h) i (by simp) (by simp)
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ ne
  have ji : j=i := by simpa using e (show j∈i::s by simp [hj])
  subst j
  exact (List.nodup_cons.mp d).1 (by simp [hj])
def twoNumFew (n x y : Nat) : Int :=
  (cycPth (x+y):Int) + ((n:Int)-(x:Int)*y)*cycPth x*cycPth y
omit [NeZero n] in
theorem twoStepFew (x y : Nat) (hx : 0<x) : (x:Int)*twoNumFew n x y + (y:Int)*((cycPth (x+y):Int)-(factorial x:Int)*cycPth y)=twoNumFew n (x+1) y := by
  have s : cycPth (x+1+y)=factorial (x+y) := by
    rw [show x+1+y=x+y+1 by omega]; rfl
  unfold twoNumFew
  rw [s,show cycPth (x+1)=factorial x from rfl,
    ← slackCyclePth (x+y) (by omega),← slackCyclePth x hx]
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one]
  grind
theorem twoCountFew (b : Times) (i : Nat) (a c : Block) (nc : c≠[]) (d : (i::(a++c)).Nodup) (A : atomFew b n (i::(a++c)) (i::a)) (C : atomFew b n (i::(a++c)) c) : anchorFew n b i (a++c)=twoNumFew n (a.length+1) c.length := by
  suffices ∀ k b i (a : Block), a.length=k → (i::(a++c)).Nodup →
      atomFew b n (i::(a++c)) (i::a) → atomFew b n (i::(a++c)) c →
      anchorFew n b i (a++c)=twoNumFew n (a.length+1) c.length from
    this _ b i a rfl d A C
  clear b i a d A C
  intro k
  induction k with
  | zero =>
    intro b i a len d A C
    have h := List.length_eq_zero_iff.mp len
    subst a
    simp only [List.nil_append,List.length_nil,Nat.zero_add] at *
    have zi : Fin.ofNat n (b i)=0 := Fin.ext (Nat.dvd_iff_mod_eq_zero.mp
      (by simpa [wtPth] using A.1))
    have g : difFew n b i = fun _ => 0 := by funext x; simp [difFew,zi,dif]
    have m : anchorFew n b i c=freeFew n b c := by unfold anchorFew; rw [g]; rfl
    rw [m,atomFreeFew b _ _ C (List.nodup_cons.mp d).2 (by simp) nc,twoNumFew,
      Nat.add_comm 1,show cycPth (c.length+1)=factorial c.length from rfl,
      ← slackCyclePth c.length (List.length_pos_iff.mpr nc),show cycPth 1=1 from rfl]
    simp only [Int.natCast_one,Int.natCast_mul]
    grind
  | succ k ih =>
    intro b i a len d A C
    have na : 0<a.length := by omega
    rw [recurrenceFew _ _ _ (headNonzeroFew _ _ _ _ d A (List.length_pos_iff.mp na)),
      removeAppFew,dRemove_const _ _ (twoNumFew n a.length c.length),
      dRemove_const _ _ ((cycPth (a.length+c.length):Int)-(factorial a.length:Int)*cycPth c.length),
      twoStepFew _ _ na]
    · intro j s p
      have q : (i::(a++c)).Perm (i::j::(a++s)) :=
        ((p.append_left a).trans List.perm_middle).cons i
      have dd := d.perm q
      have h := restrictFew _ _ _ _ _ _ A q.symm.subset (.refl _)
      have g := restrictFew _ _ _ _ _ _ C q.symm.subset p
      have m := fuseFew _ _ _ _ _ _ _ dd (fun _ e => e) h g
      have dur := (List.nodup_cons.mp dd).2
      have dd' := List.nodup_cons.mpr (And.intro
        (show i∉a++s from fun e => (List.nodup_cons.mp dd).1 (by simp [e]))
        (List.nodup_cons.mp dur).2)
      have z : (i::a++(j::s)).Nodup := d.perm ((p.append_left a).cons i)
      obtain ⟨da,ds,_⟩ := List.nodup_append.mp z
      have sz := p.length_eq
      rw [List.length_cons] at sz
      rw [branchEvalFew _ _ _ _ dd,twoForkFew _ _ _ _ _ dd h g,
        atomAnchorFew _ _ _ _ m dd' (fun _ e => e),
        atomAnchorFew _ _ _ _ h da (by intro x hx; simp at hx ⊢; grind),
        atomAnchorFew _ _ _ _ g ds (by intro x hx; simp at hx ⊢; grind),
        List.length_append,sz]
      simp only [cycPth,← Nat.add_assoc,Nat.add_sub_cancel]
    · intro j s p
      have q : (i::(a++c)).Perm (i::j::(s++c)) := (p.append_right c).cons i
      have dd := d.perm q
      have h := restrictFew _ _ _ _ _ _ A q.symm.subset (p.cons i)
      have g := restrictFew _ _ _ _ _ _ C q.symm.subset (.refl _)
      have m := shrinkFew _ _ _ _ _ _ dd (by simp) h
      have z := stayFew _ _ _ _ _ _ dd g (by simp)
      have sz := p.length_eq
      rw [List.length_cons] at sz
      have dd' : (i::(s++c)).Nodup := dd.sublist ((List.Sublist.cons j (.refl _)).cons_cons i)
      rw [branchEvalFew _ _ _ _ dd,zeroForkFew _ _ _ _ _ dd h (by simp) (by simp),
        Int.sub_zero,ih _ _ _ (by omega) dd' m z,sz]
theorem atomOfFew (b : Times) (l a : Block) (dl : l.Nodup) (pos : ∀ i, 0<b i) (mass : wtPth b l=3*n) (at₁ : atomicFew b n l) (da : a.Nodup) (ha : a ⊆ l) (wa : wtPth b a=n) : atomFew b n l a := by
  refine ⟨by rw [wa]; exact Nat.dvd_refl _,?_⟩
  intro u du hu wu i hi mi j hj
  apply Classical.byContradiction; intro e
  have p := splitPth _ _ dl du hu
  exact indivisibleFew b pos l a _ _ dl mass at₁ da ha wa p wu i j hi hj mi (by
    simp [outsidePth,ha hj,e])
theorem twoFreeFew (b : Times) (a c : Block) (na : a≠[]) (nc : c≠[]) (d : (a++c).Nodup) (A : atomFew b n (a++c) a) (C : atomFew b n (a++c) c) : freeFew n b (a++c)=(n:Int)*twoNumFew n a.length c.length := by
  cases a with
  | nil => contradiction
  | cons i a =>
    rw [List.cons_append,freeAnchorFew,twoCountFew _ _ _ _ nc d A C]
    rfl
theorem anchoredFew (b : Times) (l : Block) (a : Nat) (as : Block) (m : a + as.sum=2*n+1) (labels : l.map b=(a::as)++[n-1]) : freeFew n b l=(n:Int)*placements as (arc (0:Fin n) a) := by
  rw [← dUnanchor as a m,← labels,List.map_map]; rfl
theorem singletonAtomsFew (b : Times) (l a c : Block) (dl : l.Nodup) (pos : ∀ i, 0<b i) (mass : wtPth b l=3*n) (p : l.Perm (a++c)) (q : familyFew b n l=[a]) : atomFew b n l a ∧ atomFew b n l c := by
  have uniq (u : Block) (du : u.Nodup) (hu : u ⊆ l) (wu : wtPth b u=n) : u.Perm a := by
    obtain ⟨x,hx,px⟩ := familyAllFew _ _ _ dl u du hu wu
    rw [q,List.mem_singleton] at hx
    exact hx ▸ px
  have atomic : atomicFew b n l := fun u v du dv hu hv wu wv _ _ _ =>
    (uniq u du hu wu).trans (uniq v dv hv wv).symm
  have wa := ((familyMemFew _ _ _ _).mp (show a∈familyFew b n l by simp [q])).2
  have e : wtPth b l=wtPth b (a++c) := time_weight _ _ _ p
  rw [appendPth] at e
  obtain ⟨da,dc,dis⟩ := List.nodup_append.mp (dl.perm p)
  have hc : c ⊆ l := fun _ h => p.mem_iff.mpr (by simp [h])
  refine ⟨atomOfFew _ _ _ dl pos mass atomic da
    (fun _ h => p.mem_iff.mpr (by simp [h])) wa,?_,?_⟩
  · rw [show wtPth b c=2*n by omega]; exact Nat.dvd_mul_left _ _
  intro u du hu wu i hi iu j hj
  apply Classical.byContradiction; intro h
  let v := outsidePth l u
  have p' := splitPth _ _ dl du hu
  have dv := (List.nodup_append.mp (dl.perm p')).2.1
  have hv : v ⊆ l := fun _ h => p'.mem_iff.mpr (List.mem_append.mpr (Or.inr h))
  have jv : j∈v := by simp [v,outsidePth,hc hj,h]
  have m : wtPth b l=wtPth b u+wtPth b v :=
    (show wtPth b l=wtPth b (u++v) from time_weight _ _ _ p').trans (appendPth _ _ _)
  have su := positivePth b pos _ (show u≠[] by intro r; simp [r] at iu)
  have sv := positivePth b pos _ (show v≠[] by intro r; simp [r] at jv)
  have nu : wtPth b u≠n := fun g => dis i ((uniq u du hu g).mem_iff.mp iu) i hi rfl
  have nv : wtPth b v≠n := fun g => dis j ((uniq v dv hv g).mem_iff.mp jv) j hj rfl
  obtain ⟨k,hk⟩ := wu
  have lt : k<3 := by
    apply Classical.byContradiction; intro g
    have r := Nat.mul_le_mul_left n (show 3≤k by omega)
    rw [Nat.mul_comm n 3] at r
    omega
  rcases (show k=0 ∨ k=1 ∨ k=2 from by omega) with rfl|rfl|rfl <;>
    simp only [Nat.mul_zero,Nat.mul_one,Nat.mul_two] at hk <;> omega
theorem placementsOneFew (b : Times) (l u : Block) (dl : l.Nodup) (pos : ∀ i, 0<b i) (a : Nat) (as : Block) (m : a+as.sum=2*n+1) (labels : l.map b=(a::as)++[n-1]) (q : familyFew b n l=[u]) : placements as (arc (0:Fin n) a) = (factorial (as.length+1):Int) + ((n:Int)-(u.length:Int)*(↑(l.length-u.length) : Int)) * factorial (u.length-1) * factorial (l.length-u.length-1) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have mass : wtPth b l=3*n := by
    rw [wtPth,labels,List.sum_append,List.sum_cons,List.sum_singleton]; omega
  obtain ⟨s,w⟩ := (familyMemFew _ _ _ _).mp (show u∈familyFew b n l by simp [q])
  let v := outsidePth l u
  have p : l.Perm (u++v) := splitPth _ _ dl (dl.sublist s) s.subset
  obtain ⟨A,C⟩ := singletonAtomsFew b l u v dl pos mass p q
  have nu : u≠[] := by intro e; rw [e] at w; exact NeZero.ne n w.symm
  have nv : v≠[] := by
    have e : wtPth b l=wtPth b (u++v) := time_weight _ _ _ p
    intro h; rw [h,List.append_nil] at e; omega
  have k := p.length_eq
  rw [List.length_append] at k
  have z := congrArg List.length labels
  simp only [List.length_map,List.length_cons,List.length_append,List.length_nil] at z
  apply Int.eq_of_mul_eq_mul_left (show (n:Int)≠0 by omega)
  rw [← anchoredFew b l a as m labels,freePermFew _ _ _ p,
    twoFreeFew _ _ _ nu nv (dl.perm p)
      (restrictFew _ _ _ _ _ _ A p.symm.subset (.refl _))
      (restrictFew _ _ _ _ _ _ C p.symm.subset (.refl _)),
    twoNumFew,cycPth,cycPth,cycPth,show l.length-u.length=v.length by omega,
    show u.length+v.length-1=as.length+1 by omega]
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
set_option maxHeartbeats 1200000 in
omit [NeZero n] in
theorem threeStepFew (x y z : Nat) (hx : 0<x) (hy : 0<y) (hz : 0<z) : (x:Int)*threeNumFew n x y z + (y:Int)*acrossFew n x y z + (z:Int)*acrossFew n x z y = threeNumFew n (x+1) y z := by
  have plus (a b : Nat) (h : 0<a+b) : cycPth (a+1+b)=cycPth (a+b)*(a+b) := by
    rw [slackCyclePth _ h,show a+1+b=a+b+1 by omega]; rfl
  have u : cycPth (x+1+y+z)=cycPth (x+y+z)*(x+y+z) := by
    rw [slackCyclePth _ (by omega),show x+1+y+z=x+y+z+1 by omega]; rfl
  have e : cycPth (z+(x+1))=cycPth (x+1+z) := by rw [Nat.add_comm z]
  have g : cycPth (z+x)=cycPth (x+z) := by rw [Nat.add_comm z]
  have v : cycPth (x+z+y)=cycPth (x+y+z) := by rw [show x+z+y=x+y+z by omega]
  have r : cycPth (z+y)=cycPth (y+z) := by rw [Nat.add_comm z]
  unfold threeNumFew acrossFew twoNumFew extraFew
  simp only [u,e,g,v,r,plus x y (by omega),plus x z (by omega),
    show cycPth (x+1)=factorial x from rfl,Nat.add_sub_cancel,
    ← slackCyclePth x hx,Int.natCast_mul,Int.natCast_add,Int.natCast_one]
  unfold cycPth
  clear u e g v r plus hx hy hz
  grind
omit [NeZero n] in
theorem threeBaseFew (y z : Nat) (hy : 0<y) (hz : 0<z) : (n:Int)*twoNumFew n y z = threeNumFew n 1 y z := by
  unfold twoNumFew threeNumFew extraFew
  rw [show cycPth (1+y+z)=factorial (y+z) by rw [show 1+y+z=y+z+1 by omega]; rfl,
      show cycPth (z+1)=factorial z from rfl,show cycPth (1+y)=factorial y by rw [Nat.add_comm]; rfl,
      ← slackCyclePth (y+z) (by omega),← slackCyclePth y hy,← slackCyclePth z hz]
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one,cycPth,
    show factorial (1-1)=1 by rfl]
  grind
theorem acrossValueFew (b : Times) (i j : Nat) (a c r : Block) (nr : r≠[]) (d : (i::j::(a++c++r)).Nodup) (A : atomFew b n (i::j::(a++c++r)) (i::a)) (C : atomFew b n (i::j::(a++c++r)) (j::c)) (R : atomFew b n (i::j::(a++c++r)) r) : branchFew n b i j (a++c++r)=acrossFew n a.length (c.length+1) r.length := by
  have p : (i::j::(a++c++r)).Perm (((i::a)++(j::c))++r) := by
    simp only [List.cons_append,List.append_assoc]
    exact List.perm_middle.symm.cons i
  obtain ⟨h,dr,_⟩ := List.nodup_append.mp (d.perm p)
  obtain ⟨da,dc,_⟩ := List.nodup_append.mp h
  have ha : i::(a++r) ⊆ i::j::(a++c++r) := by intro k hk; simp at hk ⊢; grind
  have hc : j::(c++r) ⊆ i::j::(a++c++r) := by intro k hk; simp at hk ⊢; grind
  have sa : i::a ⊆ i::j::(a++c++r) := by intro k hk; simp at hk ⊢; grind
  have sc : j::c ⊆ i::j::(a++c++r) := by intro k hk; simp at hk ⊢; grind
  have sr : r ⊆ i::j::(a++c++r) := by intro k hk; simp [hk]
  have dar : (i::(a++r)).Nodup := (d.perm p).sublist
    ((List.sublist_append_left (i::a) (j::c)).append_right r)
  have dcr : (j::(c++r)).Nodup := (d.perm p).sublist
    ((List.sublist_append_right (i::a) (j::c)).append_right r)
  have dd : (i::(a++c++r)).Nodup := d.sublist ((List.Sublist.cons j (.refl _)).cons_cons i)
  have M := fuseFew _ _ _ _ _ _ _ d ((List.sublist_append_left _ _).subset) A C
  have K := stayFew _ _ _ _ _ _ d R (by simp)
  rw [branchEvalFew _ _ _ _ d,threeForkFew _ _ _ _ _ _ d A C R,
      twoCountFew _ _ _ _ nr dd M K,
      twoCountFew _ _ _ _ nr dcr (restrictFew _ _ _ _ _ _ C hc (.refl _))
        (restrictFew _ _ _ _ _ _ R hc (.refl _)),
      twoCountFew _ _ _ _ nr dar (restrictFew _ _ _ _ _ _ A ha (.refl _))
        (restrictFew _ _ _ _ _ _ R ha (.refl _)),
      atomAnchorFew _ _ _ _ A da sa,atomAnchorFew _ _ _ _ C dc sc,atomFreeFew _ _ _ R dr sr nr,
      List.length_append,Nat.add_assoc]
  rfl
theorem acrossBranchFew (b : Times) (i : Nat) (a c r : Block) (nr : r≠[]) (d : (i::(a++c++r)).Nodup) (A : atomFew b n (i::(a++c++r)) (i::a)) (C : atomFew b n (i::(a++c++r)) c) (R : atomFew b n (i::(a++c++r)) r) (j : Nat) (s : Block) (p : c.Perm (j::s)) : branchFew n b i j (a++s++r)=acrossFew n a.length c.length r.length := by
  have q : (i::(a++c++r)).Perm (i::j::(a++s++r)) :=
    (((p.append_left a).trans List.perm_middle).append_right r).cons i
  rw [acrossValueFew _ _ _ _ _ _ nr (d.perm q)
    (restrictFew _ _ _ _ _ _ A q.symm.subset (.refl _))
    (restrictFew _ _ _ _ _ _ C q.symm.subset p)
    (restrictFew _ _ _ _ _ _ R q.symm.subset (.refl _)),p.length_eq,List.length_cons]
theorem threeCountFew (b : Times) (i : Nat) (a c r : Block) (nc : c≠[]) (nr : r≠[]) (d : (i::(a++c++r)).Nodup) (A : atomFew b n (i::(a++c++r)) (i::a)) (C : atomFew b n (i::(a++c++r)) c) (R : atomFew b n (i::(a++c++r)) r) : anchorFew n b i (a++c++r)=threeNumFew n (a.length+1) c.length r.length := by
  have pc := List.length_pos_iff.mpr nc
  have pr := List.length_pos_iff.mpr nr
  suffices ∀ k b i (a : Block), a.length=k → (i::(a++c++r)).Nodup →
      atomFew b n (i::(a++c++r)) (i::a) → atomFew b n (i::(a++c++r)) c →
      atomFew b n (i::(a++c++r)) r →
      anchorFew n b i (a++c++r)=threeNumFew n (a.length+1) c.length r.length from
    this _ b i a rfl d A C R
  clear b i a d A C R
  intro k
  induction k with
  | zero =>
    intro b i a len d A C R
    have h := List.length_eq_zero_iff.mp len
    subst a
    simp only [List.nil_append,List.length_nil,Nat.zero_add] at *
    have zi : Fin.ofNat n (b i)=0 := Fin.ext (Nat.dvd_iff_mod_eq_zero.mp
      (by simpa [wtPth] using A.1))
    have g : difFew n b i = fun _ => 0 := by funext x; simp [difFew,zi,dif]
    have m : anchorFew n b i (c++r)=freeFew n b (c++r) := by unfold anchorFew; rw [g]; rfl
    have sub : c++r ⊆ i::(c++r) := by simp
    rw [m,twoFreeFew _ _ _ nc nr (List.nodup_cons.mp d).2
      (restrictFew _ _ _ _ _ _ C sub (.refl _)) (restrictFew _ _ _ _ _ _ R sub (.refl _)),
      threeBaseFew _ _ pc pr]
  | succ k ih =>
    intro b i a len d A C R
    have na : 0<a.length := by omega
    have nz := headNonzeroFew b i a (c++r) (by simpa only [List.append_assoc] using d)
      (by simpa only [List.append_assoc] using A) (List.length_pos_iff.mp na)
    rw [recurrenceFew _ _ _ nz,removeAppFew,removeAppFew,
      dRemove_const _ _ (threeNumFew n a.length c.length r.length),
      dRemove_const _ _ (acrossFew n a.length c.length r.length),
      dRemove_const _ _ (acrossFew n a.length r.length c.length),
      threeStepFew _ _ _ na pc pr]
    · intro j s p
      have perm : (a++c++r).Perm (a++r++c) := by
        rw [List.append_assoc,List.append_assoc]; exact List.perm_append_comm.append_left a
      have q := perm.cons i
      have e : (a++c++s).Perm (a++s++c) := by
        rw [List.append_assoc,List.append_assoc]; exact List.perm_append_comm.append_left a
      have g : branchFew n b i j (a++c++s)=branchFew n b i j (a++s++c) := by
        unfold branchFew diffB labelFew
        rw [balPermFew _ _ (e.map _) _,balPermFew _ _ (e.map _) _]
      rw [g]
      exact acrossBranchFew b i a r c nc (d.perm q)
        (restrictFew _ _ _ _ _ _ A q.symm.subset (.refl _))
        (restrictFew _ _ _ _ _ _ R q.symm.subset (.refl _))
        (restrictFew _ _ _ _ _ _ C q.symm.subset (.refl _)) j s p
    · intro j s p
      exact acrossBranchFew b i a c r nr d A C R j s p
    · intro j s p
      have q : (i::(a++c++r)).Perm (i::j::(s++c++r)) :=
        ((p.append_right c).append_right r).cons i
      have dd := d.perm q
      have h := restrictFew _ _ _ _ _ _ A q.symm.subset (p.cons i)
      have g := restrictFew _ _ _ _ _ _ C q.symm.subset (.refl _)
      have k' := restrictFew _ _ _ _ _ _ R q.symm.subset (.refl _)
      have m := shrinkFew _ _ _ _ _ _ dd (by intro x hx; simp [hx]) h
      have z := stayFew _ _ _ _ _ _ dd g (by intro x hx; simp [hx])
      have u := stayFew _ _ _ _ _ _ dd k' (by simp)
      have sz := p.length_eq
      rw [List.length_cons] at sz
      have dd' : (i::(s++c++r)).Nodup := dd.sublist ((List.Sublist.cons j (.refl _)).cons_cons i)
      rw [branchEvalFew _ _ _ _ dd,zeroForkFew _ _ _ _ _ dd h (by simp) (by simp),
        Int.sub_zero,ih _ _ _ (by omega) dd' m z u,sz]
theorem threeFreeFew (b : Times) (l a c r : Block) (dl : l.Nodup) (pos : ∀ i, 0<b i) (few : (familyFew b n l).length≤3) (p : l.Perm (a++c++r)) (wa : wtPth b a=n) (wc : wtPth b c=n) (wr : wtPth b r=n) : freeFew n b l=(n:Int)*threeNumFew n a.length c.length r.length := by
  have mass : wtPth b l=3*n := by
    rw [show wtPth b l=wtPth b (a++c++r) from time_weight _ _ _ p,appendPth,appendPth]
    omega
  have atom := tripleAtomicFew b l dl few (fun no => no _ _ _ p wa wc wr)
  have d := dl.perm p
  obtain ⟨dc,dr,_⟩ := List.nodup_append.mp d
  obtain ⟨da,db,_⟩ := List.nodup_append.mp dc
  have A := atomOfFew b l a dl pos mass atom da (fun _ h => p.mem_iff.mpr (by simp [h])) wa
  have C := atomOfFew b l c dl pos mass atom db (fun _ h => p.mem_iff.mpr (by simp [h])) wc
  have R := atomOfFew b l r dl pos mass atom dr (fun _ h => p.mem_iff.mpr (by simp [h])) wr
  have nc : c≠[] := by rintro rfl; exact NeZero.ne n wc.symm
  have nr : r≠[] := by rintro rfl; exact NeZero.ne n wr.symm
  cases a with
  | nil => exact False.elim (NeZero.ne n wa.symm)
  | cons i a =>
    rw [freePermFew _ _ _ p,List.cons_append,List.cons_append,freeAnchorFew,
      threeCountFew _ _ _ _ _ nc nr d
        (restrictFew _ _ _ _ _ _ A p.symm.subset (.refl _))
        (restrictFew _ _ _ _ _ _ C p.symm.subset (.refl _))
        (restrictFew _ _ _ _ _ _ R p.symm.subset (.refl _))]
    rfl
omit [NeZero n] in
theorem threeEvalFew (l a c r : Block) (p : l.Perm (a++c++r)) (ha : 0<a.length) (hc : 0<c.length) (hr : 0<r.length) : threeNumFew n a.length c.length r.length = polynomialFew n l a c r := by
  have sz := p.length_eq
  simp only [List.length_append] at sz
  have e (x y : Block) (hx : 0<x.length) (hy : 0<y.length) :
      splitTermPth n (x,y)-(factorial x.length:Int)*factorial y.length =
      ((n:Int)-(x.length:Int)*y.length)*cycPth x.length*cycPth y.length := by
    rw [← slackCyclePth _ hx,← slackCyclePth _ hy,Int.natCast_mul,Int.natCast_mul]
    unfold splitTermPth
    grind
  rw [polynomialValueFew _ _ _ _ _ p ha hc hr,basicPth,tc,tc,tc,tn,
      e a (c++r) ha (by rw [List.length_append]; omega),
      e c (r++a) hc (by rw [List.length_append]; omega),
      e r (a++c) hr (by rw [List.length_append]; omega),sz]
  simp only [threeNumFew,List.length_append,Int.natCast_add]
  omega
theorem placementsThreeFew (b : Times) (l a c r : Block) (dl : l.Nodup) (pos : ∀ i, 0<b i) (few : (familyFew b n l).length≤3) (p : l.Perm (a++c++r)) (wa : wtPth b a=n) (wc : wtPth b c=n) (wr : wtPth b r=n) (x : Nat) (xs : Block) (m : x+xs.sum=2*n+1) (labels : l.map b=(x::xs)++[n-1]) : placements xs (arc (0:Fin n) x) = basicPth n l (splitsFew l (familyFew b n l)) + extraFew n l.length a.length c.length r.length := by
  have ha : 0<a.length := List.length_pos_iff.mpr (by rintro rfl; exact NeZero.ne n wa.symm)
  have hc : 0<c.length := List.length_pos_iff.mpr (by rintro rfl; exact NeZero.ne n wc.symm)
  have hr : 0<r.length := List.length_pos_iff.mpr (by rintro rfl; exact NeZero.ne n wr.symm)
  apply Int.eq_of_mul_eq_mul_left (show (n:Int)≠0 by exact_mod_cast NeZero.ne n)
  rw [← anchoredFew b l x xs m labels,threeFreeFew b l a c r dl pos few p wa wc wr,
    threeEvalFew _ _ _ _ p ha hc hr,tripleFormulaFew _ _ _ _ _ dl few p wa wc wr]
theorem placementsExampleFew : placements [2,4,4,6] (arc (0:Fin 8) 1) = 144 := by
  have pos (i) : 0 < lengthsFew i := by unfold lengthsFew; split <;> decide
  have p : [0,1,2,3,4,5].Perm ([0,5]++[1,4]++[2,3]) := by
    apply extPth _ _ (by decide) (by decide)
    intro x; simp; grind
  rw [placementsThreeFew lengthsFew _ _ _ _ (by decide) pos (by decide) p
    (by decide) (by decide) (by decide) _ _ (by decide) (by decide)]
  decide
omit [NeZero n] in
theorem noPairsFew (b : Times) (l a c : Block) (p : l.Perm (a++c)) (wa : wtPth b a=n) (no : noTriplePth b n l) : dPairs n b c=[] := by
  apply Classical.byContradiction; intro ne
  obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨g,h⟩ := List.mem_filter.mp hq
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact no a q.1 q.2 (by rw [List.append_assoc]; exact p.trans ((dFirst_perm c q g).append_left a)) wa h.1 h.2
omit [NeZero n] in
theorem noQuadFew (b : Times) (l : Block) (no : noTriplePth b n l) : dQuad n b l=0 := by
  have e : dTriples n b l=[] := by
    apply Classical.byContradiction; intro ne
    obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨r,hr,m⟩ := List.mem_flatMap.mp hq
    split at m
    · rename_i wa
      rw [noPairsFew b _ _ _ (dFirst_perm l r hr) wa no] at m
      simp at m
    simp at m
  rw [dQuad,e,tn]
theorem complementHFew (b : Times) (l a c : Block) (dl : l.Nodup) (pos : ∀ i, 0<b i) (mass : wtPth b l=3*n) (p : l.Perm (a++c)) (wa : wtPth b a=n) (no : noTriplePth b n l) : dH n b c = dC c := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have e : wtPth b l=wtPth b (a++c) := time_weight _ _ _ p
  rw [appendPth] at e
  have wc : wtPth b c=2*n := by omega
  have dc := (List.nodup_append.mp (dl.perm p)).2.1
  have prim : primitiveFew n (c.map b) := by
    intro u v q nu nv div
    obtain ⟨s,ps,g⟩ := perm_liftD _ _ _ q
    let x := s.take u.length
    let y := s.drop u.length
    have px : x.map b=u := by unfold x; rw [List.map_take,g,List.take_left]
    have py : y.map b=v := by unfold y; rw [List.map_drop,g,List.drop_left]
    have nx : x≠[] := by intro h; rw [h] at px; exact nu px.symm
    have ny : y≠[] := by intro h; rw [h] at py; exact nv py.symm
    have k : c.Perm (x++y) := by unfold x y; rw [List.take_append_drop]; exact ps.symm
    have m : wtPth b c=wtPth b (x++y) := time_weight _ _ _ k
    rw [appendPth] at m
    have dx : n ∣ wtPth b x := by rw [wtPth,px]; exact div
    have dy : n ∣ wtPth b y := by
      have r : n ∣ wtPth b x+wtPth b y := by rw [← m,wc]; exact Nat.dvd_mul_left _ _
      exact (Nat.dvd_add_iff_right dx).mpr r
    have sx := Nat.le_of_dvd (positivePth _ pos _ nx) dx
    have sy := Nat.le_of_dvd (positivePth _ pos _ ny) dy
    exact no a x y (by rw [List.append_assoc]; exact p.trans (k.append_left a))
      wa (by omega) (by omega)
  have g := dAll_two b c dc pos wc
  unfold wtPth at wc
  rw [dAll_bal b c dc pos (by omega),dPairC,noPairsFew b _ _ _ p wa no,tn,
    Int.mul_zero,Int.add_zero] at g
  apply Int.eq_of_mul_eq_mul_left (show (n:Int)≠0 by omega)
  rw [← g]
  change freeFew n b c=_
  cases c with
  | nil => simp at wc; omega
  | cons i u =>
    have div : n ∣ b i+(u.map b).sum := by
      simp only [List.map_cons,List.sum_cons] at wc
      rw [wc]; exact Nat.dvd_mul_left _ _
    have r := primitiveCountFew _ _ div prim
    rw [freeAnchorFew]
    simp [anchorFew,labelFew,difFew,Function.comp_def] at r ⊢
    simp [dC,r]
theorem noTripleCoefficientsFew (b : Times) (l : Block) (dl : l.Nodup) (pos : ∀ i, 0<b i)
    (a : Nat) (as : Block) (m : a+as.sum=2*n+1) (labels : l.map b=(a::as)++[n-1])
    (no : noTriplePth b n l) :
    placements as (arc (0:Fin n) a) = dH n b l + (n:Int)*tot (dFirst l)
      (fun p => if (p.1.map b).sum=n ∨ (p.2.map b).sum=n then dC p.1*dC p.2 else 0) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have mass : wtPth b l=3*n := by
    rw [wtPth,labels,List.sum_append,List.sum_cons,List.sum_singleton]; omega
  rw [dQuadratic_formula _ _ dl pos _ _ m labels,noQuadFew b l no,Int.mul_zero,Int.add_zero]
  congr 2
  apply dTot_congr
  intro p hp
  have e := dFirst_perm _ _ hp
  by_cases u : (p.1.map b).sum=n
  · simp [u,complementHFew b _ _ _ dl pos mass e u no]
  by_cases v : (p.2.map b).sum=n
  · simp [u,v,complementHFew b _ _ _ dl pos mass (e.trans List.perm_append_comm) v no,
      Int.mul_comm]
  simp [u,v]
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
theorem rIncMem (ds : DShape) (u : Block) (sel : DVtx → Block) (p : u.Perm (ds.flatMap sel)) (t : Nat → DVert ds) (ht : dInc ds sel t) (i : Nat) (hi : i∈u) : i∈sel (t i).val := by
  obtain ⟨v,hv,g⟩ := List.mem_flatMap.mp (p.mem_iff.mp hi)
  rw [ht ⟨v,hv⟩ i g]
  exact g
theorem rIncAgree (ds : DShape) (u : Block) (sel : DVtx → Block)
    (p : u.Perm (ds.flatMap sel)) (t h : Nat → DVert ds)
    (ht : dInc ds sel t) (hh : dInc ds sel h)
    (i : Nat) (hi : i∈u) : h i=t i :=
  hh (t i) i (rIncMem _ _ _ p t ht i hi)
theorem rOutCount (ds : DShape) (u : Block) (hd : ds∈dShapes u.length u u) (du : u.Nodup) (t : Nat → DVert ds) (ht : dInc ds Prod.fst t) (v : DVert ds) : (u.map t).count v=v.val.1.length := by
  obtain ⟨p,_,_⟩ := dShape_data _ _ _ _ hd
  have d : v.val.1.Nodup := (List.pairwise_flatMap.mp (du.perm p)).1 v.val v.property
  rw [List.count_eq_length_filter,List.filter_map,List.length_map]
  apply List.Perm.length_eq
  apply extPth _ _ (du.sublist List.filter_sublist) d
  intro i
  simp only [List.mem_filter,Function.comp_apply,beq_iff_eq]
  constructor
  · rintro ⟨hi,e⟩
    rw [← e]
    exact rIncMem _ _ _ p t ht i hi
  · intro h
    exact ⟨(dShape_support _ _ hd _ v.property).1 h,ht _ _ h⟩
theorem rGraph (ds : DShape) (u : Block) (hd : ds∈dShapes u.length u u) (t h : Nat → DVert ds) (ht : dInc ds Prod.fst t) (hh : dInc ds Prod.snd h) (conn : dConn u ds) : balanced t h u ∧ joined t h u := by
  constructor
  · intro f
    have e := dGraph_bal ds u hd t h ht hh f
    have m := List.attach_map_val (l:=u) (f:=fun i => f (t i)-f (h i))
    exact (congrArg List.sum m).symm.trans e
  · intro P g
    exact dGraph_conn ds u hd t h ht hh conn P (fun i _ => g _ i.property)
def rLength (b : Times) (n : Nat) (u : Block) : Times :=
  fun i => if i∈u then b i else n
theorem rLenEq (b : Times) (n : Nat) (u w : Block) (s : w⊆u) : wtPth (rLength b n u) w=wtPth b w := by
  have e : w.map (rLength b n u)=w.map b := List.map_inj_left.mpr
    (fun i h => by simp [rLength,s h])
  simp only [wtPth,e]
theorem rLenNo (b : Times) (n : Nat) (u : Block) (no : noTriplePth b n u) : noTriplePth (rLength b n u) n u := by
  intro a c d p e g k
  have aux (a' : Block) (s : a'⊆a++c++d) := rLenEq b n u a' (s.trans p.symm.subset)
  rw [aux a (fun i h => by simp [h])] at e
  rw [aux c (fun i h => by simp [h])] at g
  rw [aux d (fun i h => by simp [h])] at k
  exact no _ _ _ p e g k
theorem rIncidence [NeZero n] (b : Times) (u : Block) (ds : DShape) (hd : ds∈dShapes u.length u u) (du : u.Nodup) (ne : u≠[]) (conn : dConn u ds) (ok : dOK n b ds) : ∃ t h : Nat → DVert ds, ∃ f : DVert ds → Fin n, dInc ds Prod.fst t ∧ dInc ds Prod.snd h ∧ balanced t h u ∧ joined t h u ∧ respects t h (fun i => Fin.ofNat n (rLength b n u i)) f := by
  obtain ⟨p,q,_⟩ := dShape_data _ _ _ _ hd
  obtain ⟨t,ht,mt⟩ := dInc_exists _ _ _ p du ne
  obtain ⟨h,hh,mh⟩ := dInc_exists _ _ _ q du ne
  let h' (i) := if i∈u then h i else t i
  have hh' : dInc ds Prod.snd h' := by
    intro v i hi
    simp [h',(dShape_support _ _ hd _ v.property).2 hi,hh v i hi]
  obtain ⟨bal,jo⟩ := rGraph _ _ hd t h' ht hh' conn
  obtain ⟨x,hx⟩ := ok
  let f (v : DVert ds) := Classical.choose (hx v.val v.property)
  have g (v : DVert ds) :
      dSame x v.val.1 (f v) ∧ dSame (dEnd b x) v.val.2 (f v) :=
    Classical.choose_spec (hx v.val v.property)
  refine ⟨t,h',f,ht,hh',bal,jo,?_⟩
  intro i
  by_cases hi : i∈u
  · simp only [h',rLength,hi,ite_true]
    exact ((g (h i)).2 i (mh i hi)).symm.trans
      (congrArg (· + Fin.ofNat n (b i)) ((g (t i)).1 i (mt i hi)))
  · have z : Fin.ofNat n n=0 := Fin.ext (Nat.mod_self n)
    simp only [h',rLength,hi,ite_false,z,Fin.add_zero]
theorem rLenPos [NeZero n] (b : Times) (pos : ∀ i, 0<b i) (u : Block) : ∀ i, 0<rLength b n u i := by
  intro i
  unfold rLength
  split
  · exact pos i
  exact Nat.pos_of_ne_zero (NeZero.ne n)
theorem rMarkEq (ds : DShape) (u : Block) (hd : ds∈dShapes u.length u u) (du : u.Nodup) (t : Nat → DVert ds) (ht : dInc ds Prod.fst t) (a c : Block) (p : u.Perm (a++c)) (da : (a.map t).Nodup) (dc : (c.map t).Nodup) : commonPth t a c=rMark ∧ ∀ v : DVert ds, v.val.1.length≤2 := by
  have e (v : DVert ds) := rOutCount _ _ hd du t ht v
  constructor
  · funext v
    unfold rMark commonPth
    rw [← e v,(p.map t).count_eq,List.map_append,List.count_append,da.count,dc.count]
    by_cases g : v∈a.map t <;> by_cases k : v∈c.map t <;> simp [g,k]
  · intro v
    rw [← e v,(p.map t).count_eq,List.map_append,List.count_append,da.count,dc.count]
    split <;> split <;> omega
theorem rSimpleDegree (ds : DShape) (u : Block) (hd : ds∈dShapes u.length u u) (du : u.Nodup) (a : Block) (p : u.Perm a) (g : rSimple ds a) (v : DVert ds) : v.val.1.length≤1 := by
  obtain ⟨t,h,ht,_,_,d,_⟩ := g
  rw [← rOutCount _ _ hd du t ht v,(p.map t).count_eq,d.count]
  split <;> omega
theorem rSplit (t h : Nat → V) (p : V → Bool) (x y : V) (ps qs : PairsPth) : chainPth t h p y x (ps++qs) ↔ ∃ z, chainPth t h p z x ps ∧ chainPth t h p y z qs := by
  induction ps generalizing x with
  | nil => simp [chainPth]
  | cons a ps ih =>
    rw [List.cons_append,chainPth]
    constructor
    · rintro ⟨z,r,s,w⟩
      obtain ⟨v,e,g⟩ := (ih z).mp w
      exact ⟨v,⟨z,r,s,e⟩,g⟩
    · rintro ⟨v,⟨z,r,s,e⟩,g⟩
      exact ⟨z,r,s,(ih z).mpr ⟨v,e,g⟩⟩
theorem rBothAppend (ps qs : PairsPth) : bothPth (ps++qs)=bothPth ps++bothPth qs := by
  induction ps with
  | nil => rfl
  | cons d ps ih =>
    rcases d with ⟨a,c⟩
    simp [bothPth,ih]
theorem rSmaller (a c : Block) (nd : (a++c).Nodup) (na : a≠[]) (nc : c≠[]) : rSmall a c ∨ rSmall c a := by
  have h := (List.nodup_append.mp nd).2.2
  obtain ⟨i,hi,g⟩ := first_ready a (List.length_pos_iff.mpr na)
  obtain ⟨j,hj,k⟩ := first_ready c (List.length_pos_iff.mpr nc)
  have e := h i hi j hj
  by_cases u : i<j
  · exact Or.inl ⟨i,hi,fun y m => Nat.lt_of_lt_of_le u (k y m)⟩
  exact Or.inr ⟨j,hj,fun y m => Nat.lt_of_lt_of_le (by omega) (g y m)⟩
theorem rSortBlue (b : Times) (t h : Nat → V) (p : V → Bool) (x y : V) (ps : PairsPth) (w : chainPth t h p y x ps) (d : (bothPth ps).Nodup) (g : bluePth b ps) : ∃ qs, (bothPth ps).Perm (bothPth qs) ∧ chainPth t h p y x qs ∧ bluePth b qs ∧ ∀ a∈qs, rSmall a.1 a.2 := by
  induction ps generalizing x with
  | nil => exact ⟨[],.refl _,w,g,by simp⟩
  | cons a ps ih =>
    rcases a with ⟨a,c⟩
    obtain ⟨z,r,s,k⟩ := w
    rw [bothPth,← List.append_assoc] at d
    obtain ⟨da,dp,_⟩ := List.nodup_append.mp d
    obtain ⟨qs,u,v,e,j⟩ := ih _ k dp (fun i h => g _ (by simp [h]))
    have eq : wtPth b a=wtPth b c := g (a,c) (by simp)
    rcases rSmaller a c da r.1 s.1 with m|m
    · refine ⟨(a,c)::qs,u.append_left c |>.append_left a,⟨z,r,s,v⟩,?_,?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl|l
        · exact eq
        exact e i l
      · intro i hi
        rcases List.mem_cons.mp hi with rfl|l
        · exact m
        exact j i l
    · refine ⟨(c,a)::qs,?_,⟨z,s,r,v⟩,?_,?_⟩
      · exact (List.perm_append_comm_assoc a c _).trans ((u.append_left a).append_left c)
      · intro i hi
        rcases List.mem_cons.mp hi with rfl|l
        · exact eq.symm
        exact e i l
      · intro i hi
        rcases List.mem_cons.mp hi with rfl|l
        · exact m
        exact j i l
theorem rSortCode (b : Times) (n : Nat) (u : Block) (du : u.Nodup) (ds : DShape) (ps : PairsPth) (p : u.Perm (bothPth ps)) (red : redPth (rLength b n u) n ps) (draw : rDraw ds ps) : ∃ qs, rCode b n u qs ∧ rDraw ds qs := by
  obtain ⟨t,h,ht,hh,x,w⟩ := draw
  obtain ⟨as',d,cs,e,blue,ex⟩ := red
  subst ps
  rcases d with ⟨a,c⟩
  obtain ⟨z,j,k⟩ := (rSplit t h rMark x x _ _).mp w
  obtain ⟨y,r,s,g⟩ := k
  let es := cs++as'
  have m : chainPth t h rMark z y es :=
    (rSplit t h rMark y z _ _).mpr ⟨x,g,j⟩
  have q : u.Perm (a++(c++bothPth es)) := by
    apply p.trans
    simp only [rBothAppend,bothPth,es]
    simpa only [List.append_assoc] using
      (List.perm_append_comm (l₁:=bothPth as') (l₂:=a++(c++bothPth cs)))
  have l : wtPth b c=wtPth b a+n := by
    have fa : a⊆u := fun i hi => q.mem_iff.mpr (by simp [hi])
    have fc : c⊆u := fun i hi => q.mem_iff.mpr (by simp [hi])
    rw [← rLenEq b n _ _ fc,← rLenEq b n _ _ fa]
    exact ex
  have d' := (List.nodup_append.mp (List.nodup_append.mp (du.perm q)).2.1).2.1
  have eb : bluePth b es := by
    intro i hi
    have fi : i∈as'++cs := List.perm_append_comm.mem_iff.mp hi
    have sub : bothPth es⊆u := fun j hj => q.mem_iff.mpr (by simp [hj])
    have f₁ : i.1⊆u := fun j hj => sub ((bothPermPth es).mem_iff.mpr
      (List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨i,hi,hj⟩))))
    have f₂ : i.2⊆u := fun j hj => sub ((bothPermPth es).mem_iff.mpr
      (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨i,hi,hj⟩))))
    rw [← rLenEq b n _ _ f₁,← rLenEq b n _ _ f₂]
    exact blue _ fi
  obtain ⟨qs,uq,v,bq,sm⟩ := rSortBlue b _ _ _ _ _ _ m d' eb
  have fin : chainPth t h rMark z z ((a,c)::qs) := ⟨y,r,s,v⟩
  exact ⟨(a,c)::qs,⟨q.trans ((uq.append_left c).append_left a),
    nonemptyPth _ _ _ _ _ _ fin,⟨a,c,qs,rfl,l,bq,sm⟩⟩,⟨t,h,ht,hh,z,fin⟩⟩
theorem rAnchor (ds : DShape) (a : Nat) (u l : Block) (p : (a::u).Perm l) (g : rSimple ds l) : ∃ w, w.Perm u ∧ rSimple ds (a::w) := by
  obtain ⟨t,h,ht,hh,_,nd,x,w⟩ := g
  obtain ⟨m,k,e⟩ := List.append_of_mem (p.mem_iff.mp (show a∈a::u by simp))
  subst l
  obtain ⟨z,r,s⟩ := (trace_join _ _ _ _ _ _).mp w
  have q : (m++a::k).Perm (a::(k++m)) := List.perm_append_comm (l₁:=m) (l₂:=a::k)
  exact ⟨k++m,(p.trans q).cons_inv.symm,t,h,ht,hh,by simp,nd.perm (q.map t),z,
    (trace_join t h z z (a::k) m).mpr ⟨x,s,r⟩⟩
theorem rClassify [NeZero n] (b : Times) (u : Block) (ds : DShape) (hd : ds∈dShapes u.length u u) (du : u.Nodup) (pos : ∀ i, 0<b i) (mass : wtPth b u=3*n) (no : noTriplePth b n u) (conn : dConn u ds) (ok : dOK n b ds) : (∀ v : DVert ds, v.val.1.length≤2) ∧ ((∃ l, u.Perm l ∧ rSimple ds l) ∨ ∃ ps, rCode b n u ps ∧ rDraw ds ps) := by
  have ne : u≠[] := by
    intro e
    have hn := Nat.pos_of_ne_zero (NeZero.ne n)
    rw [e,show wtPth b []=0 from rfl] at mass
    omega
  obtain ⟨t,h,f,ht,hh,bal,jo,q⟩ := rIncidence b _ _ hd du ne conn ok
  have m := (rLenEq b n u u (fun _ g => g)).trans mass
  rcases connectedPth _ _ _ _ q (rLenPos b pos u) _ m (rLenNo _ _ _ no) bal jo with
    ⟨l,p,g⟩|⟨x,ps,p,da,dc,w,_,_,r⟩
  · have simple : rSimple ds l := ⟨t,h,ht,hh,g⟩
    exact ⟨fun v => Nat.le_trans (rSimpleDegree _ _ hd du _ p simple v) (by decide),
      Or.inl ⟨l,p,simple⟩⟩
  obtain ⟨e,d⟩ := rMarkEq _ _ hd du t ht _ _ p da dc
  rw [e] at w
  exact ⟨d,Or.inr (rSortCode b n u du ds ps (p.trans (bothPermPth _).symm) r ⟨t,h,ht,hh,x,w⟩)⟩
theorem rDegree [NeZero n] (b : Times) (u : Block) (ds : DShape)
    (hd : ds∈dShapes u.length u u) (du : u.Nodup) (pos : ∀ i, 0<b i)
    (mass : wtPth b u=3*n) (no : noTriplePth b n u) (conn : dConn u ds) (ok : dOK n b ds)
    (v : DVert ds) : v.val.1.length≤2 :=
  (rClassify b u ds hd du pos mass no conn ok).1 v
theorem rExtract [NeZero n] (b : Times) (a : Nat) (u : Block) (ds : DShape) (hd : ds∈dShapes (a::u).length (a::u) (a::u)) (du : (a::u).Nodup) (pos : ∀ i, 0<b i) (mass : wtPth b (a::u)=3*n) (no : noTriplePth b n (a::u)) (conn : dConn (a::u) ds) (ok : dOK n b ds) : (∃ w, w.Perm u ∧ rSimple ds (a::w)) ∨ ∃ ps, rCode b n (a::u) ps ∧ rDraw ds ps := by
  rcases (rClassify _ _ _ hd du pos mass no conn ok).2 with ⟨l,p,g⟩|d
  · exact Or.inl (rAnchor _ _ _ _ p g)
  exact Or.inr d
theorem rExtractComplement [NeZero n] (b : Times) (a : Nat) (u l c : Block) (ds : DShape) (hd : ds∈dShapes (a::u).length (a::u) (a::u)) (du : (a::u).Nodup) (pos : ∀ i, 0<b i) (mass : wtPth b l=3*n) (no : noTriplePth b n l) (split : l.Perm (c++(a::u))) (wa : wtPth b c=n) (conn : dConn (a::u) ds) (ok : dOK n b ds) : ∃ w, w.Perm u ∧ rSimple ds (a::w) := by
  obtain ⟨t,h,f,ht,hh,bal,jo,q⟩ := rIncidence b _ _ hd du (by simp) conn ok
  obtain ⟨w,p,r⟩ := euler_tour _ _ _ bal jo (t a)
  obtain ⟨ws,g,cy⟩ := cycle_decomposition _ _ _ _ r
  have e := p.trans g
  have s := split.trans (e.append_left c)
  have m : wtPth b (c++ws.flatten)=3*n := (time_weight _ _ _ s.symm).trans mass
  rw [appendPth] at m
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have lower (v : Block) (hv : v∈ws) : n≤wtPth b v := by
    have sub : v⊆a::u := fun i hi => e.mem_iff.mpr (List.mem_flatten.mpr ⟨v,hv,hi⟩)
    rw [← rLenEq b n _ _ sub]
    exact (simpleMassPth _ _ _ _ q (rLenPos b pos _) v (cy v hv)).1
  cases ws with
  | nil => simp only [List.flatten_nil,show wtPth b []=0 from rfl] at m; omega
  | cons v ws =>
    cases ws with
    | nil =>
      simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at e
      exact rAnchor _ _ _ _ e ⟨t,h,ht,hh,cy v (by simp)⟩
    | cons z ws =>
      obtain ⟨k,j⟩ := And.intro (lower v (by simp)) (lower z (by simp))
      simp only [List.flatten_cons,appendPth] at m s
      exact False.elim (no c v (z++ws.flatten) (by rw [List.append_assoc]; exact s)
        wa (by omega) (by rw [appendPth]; omega))
theorem rSimpleUnique (a : Nat) (u : Block) (ds : DShape) (hd : ds∈dShapes (a::u).length (a::u) (a::u)) (w z : Block) (pw : w.Perm u) (pz : z.Perm u) (g : rSimple ds (a::w)) (k : rSimple ds (a::z)) : w=z := by
  obtain ⟨t,h,ht,hh,_,nd,x,r⟩ := g
  obtain ⟨t',h',ht',hh',_,_,y,s⟩ := k
  obtain ⟨p,q,_⟩ := dShape_data _ _ _ _ hd
  have e : sameOnPth (a::z) t' h' t h := by
    intro i hi
    have sub := (pz.cons a).mem_iff.mp hi
    exact ⟨rIncAgree _ _ _ p _ _ ht' ht i sub,rIncAgree _ _ _ q _ _ hh' hh i sub⟩
  have s' := keepTracePth _ _ _ _ _ _ _ s e
  have aux (v l : Block) (p : v.Perm l) (sub : v⊆a::w) (o : DVert ds)
      (m : traceWalk t h o v x) (n : traceWalk t h o l y) : v=l := by
    induction v generalizing l o with
    | nil => exact p.symm.eq_nil.symm
    | cons i v ih =>
      cases l with
      | nil => simp at p
      | cons j l =>
        rw [traceWalk] at m n
        have hv := sub (show i∈i::v by simp)
        have hl := sub (p.mem_iff.mpr (show j∈j::l by simp))
        have eq := injectTailPth _ _ nd i j hv hl (m.1.symm.trans n.1)
        subst j
        rw [ih l p.cons_inv (fun k g => sub (by simp [g])) _ m.2 n.2]
  rw [traceWalk] at r s'
  exact aux _ _ (pw.trans pz.symm) (fun i hi => by simp [hi]) _ r.2 s'.2
theorem rExclusion (b : Times) (n : Nat) (u : Block) (ds : DShape) (hd : ds∈dShapes u.length u u) (du : u.Nodup) (w : Block) (p : u.Perm w) (g : rSimple ds w) (ps : PairsPth) (c : rCode b n u ps) (k : rDraw ds ps) : False := by
  obtain ⟨_,_,a,d,z,e,_⟩ := c
  subst ps
  obtain ⟨t,h,_,_,x,_,r,_,_⟩ := k
  have m := of_decide_eq_true r.2.2.1
  have y := rSimpleDegree _ _ hd du _ p g x
  omega
theorem rMoveLeg {p : V → Bool} (t h t' h' : Nat → V) (a : Block) (x y : V) (r : legPth t h p x y a) (m : sameOnPth a t h t' h') : legPth t' h' p x y a := by
  have e : a.tail.map t'=a.tail.map t :=
    List.map_inj_left.mpr (fun i hi => (m i (List.mem_of_mem_tail hi)).1)
  refine ⟨r.1,keepTracePth _ _ _ _ _ _ _ r.2.1 m,r.2.2.1,?_⟩
  unfold marksPth
  rw [e]
  exact r.2.2.2
theorem rMoveChain {p : V → Bool} (t h t' h' : Nat → V) (ps : PairsPth) (x y : V) (r : chainPth t h p y x ps) (m : sameOnPth (bothPth ps) t h t' h') : chainPth t' h' p y x ps := by
  induction ps generalizing x with
  | nil => exact r
  | cons d ps ih =>
    rcases d with ⟨a,c⟩
    obtain ⟨z,e,g,w⟩ := r
    exact ⟨z,rMoveLeg _ _ _ _ _ _ _ e (fun i h => m _ (by simp [bothPth,h])),
      rMoveLeg _ _ _ _ _ _ _ g (fun i h => m _ (by simp [bothPth,h])),
      ih _ w (fun i h => m _ (by simp [bothPth,h]))⟩
theorem rUnmarked (ds : DShape) (u : Block) (hd : ds∈dShapes u.length u u) (t : Nat → DVert ds) (ht : dInc ds Prod.fst t) (i j : Nat) (hi : i∈u) (hj : j∈u) (eq : t i=t j) (m : rMark (t i)≠true) : i=j := by
  have p := (dShape_data _ _ _ _ hd).1
  have a := rIncMem _ _ _ p t ht i hi
  have c := rIncMem _ _ _ p t ht j hj
  rw [← eq] at c
  have e : (t i).val.1.length=1 := by
    have := List.length_pos_of_mem a
    simp [rMark] at m
    omega
  obtain ⟨z,r⟩ := List.length_eq_one_iff.mp e
  rw [r,List.mem_singleton] at a c
  exact a.trans c.symm
theorem rLegFirst (t h : Nat → V) (p : V → Bool) (x y : V) (a : Block) (r : legPth t h p x y a) : a.headD 0 ∈ a ∧ t (a.headD 0)=x := by
  cases a with
  | nil => exact False.elim (r.1 rfl)
  | cons i a => exact ⟨by simp,(show x=t i ∧ _ from r.2.1).1.symm⟩
theorem rLegMarked (t h : Nat → V) (p : V → Bool) (x y : V) (a : Block) (r : legPth t h p x y a) (i : Nat) (hi : i∈a) (m : p (t i)=true) : t i=x := by
  cases a with
  | nil => contradiction
  | cons j a =>
    rcases List.mem_cons.mp hi with rfl|g
    · exact (show x=t i ∧ _ from r.2.1).1.symm
    have z : t i∈marksPth t p (j::a).tail :=
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨i,g,rfl⟩,m⟩
    rw [r.2.2.2] at z
    contradiction
theorem rLegSame (ds : DShape) (u : Block) (hd : ds∈dShapes u.length u u) (t h : Nat → DVert ds) (ht : dInc ds Prod.fst t) (x y z : DVert ds) (a c : Block) (ha : a⊆u) (hc : c⊆u) (r : legPth t h rMark x y a) (s : legPth t h rMark x z c) (my : rMark y=true) (mz : rMark z=true) (e : a.headD 0=c.headD 0) : a=c ∧ y=z := by
  cases a with
  | nil => exact False.elim (r.1 rfl)
  | cons i a =>
    cases c with
    | nil => exact False.elim (s.1 rfl)
    | cons j c =>
      change i=j at e
      subst j
      obtain ⟨g,k⟩ := traceUniquePth _ _ _ _ (rUnmarked _ _ hd t ht) a c (h i) y z
        (show x=t i ∧ _ from r.2.1).2 (show x=t i ∧ _ from s.2.1).2
        r.2.2.2 s.2.2.2 (fun m hm => ha (by simp [hm])) (fun m hm => hc (by simp [hm])) my mz
      exact ⟨by rw [g],k⟩
theorem rTwoHeads (l : Block) (lim : l.length≤2) (i j : Nat) (hi : i∈l) (hj : j∈l) (ne : i≠j) (k : Nat) (hk : k∈l) : k=i ∨ k=j := by
  by_cases a : k=i
  · exact Or.inl a
  by_cases c : k=j
  · exact Or.inr c
  have d : [k,i,j].Nodup := by simp [a,c,ne]
  have e := d.length_le_of_subset (l₂:=l) (by
    intro y h
    simp at h
    rcases h with rfl|rfl|rfl <;> assumption)
  simp only [List.length_cons,List.length_nil] at e
  omega
theorem rFork (ds : DShape) (u : Block) (hd : ds∈dShapes u.length u u) (lim : ∀ v : DVert ds, v.val.1.length≤2) (t h : Nat → DVert ds) (ht : dInc ds Prod.fst t) (x y z : DVert ds) (a c g k : Block) (sa : (a++c)⊆u) (sg : (g++k)⊆u) (da : (a++c).Nodup) (dg : (g++k).Nodup) (r : legPth t h rMark x y a) (s : legPth t h rMark x y c) (w : legPth t h rMark x z g) (v : legPth t h rMark x z k) (my : rMark y=true) (mz : rMark z=true) : y=z ∧ ((a=g ∧ c=k) ∨ (a=k ∧ c=g)) := by
  obtain ⟨ia,ea⟩ := rLegFirst _ _ _ _ _ _ r
  obtain ⟨ic,ec⟩ := rLegFirst _ _ _ _ _ _ s
  obtain ⟨ig,eg⟩ := rLegFirst _ _ _ _ _ _ w
  obtain ⟨ik,ek⟩ := rLegFirst _ _ _ _ _ _ v
  have ac := (List.nodup_append.mp da).2.2 _ ia _ ic
  have gk := (List.nodup_append.mp dg).2.2 _ ig _ ik
  have ha : a⊆u := fun i m => sa (by simp [m])
  have hc : c⊆u := fun i m => sa (by simp [m])
  have hg : g⊆u := fun i m => sg (by simp [m])
  have hk : k⊆u := fun i m => sg (by simp [m])
  have inc (i : Nat) (hi : i∈u) (e : t i=x) : i∈x.val.1 :=
    e ▸ rIncMem _ _ _ (dShape_data _ _ _ _ hd).1 t ht i hi
  have two := rTwoHeads _ (lim x) _ _ (inc _ (ha ia) ea) (inc _ (hc ic) ec) ac
  rcases two _ (inc _ (hg ig) eg) with m|m <;>
    rcases two _ (inc _ (hk ik) ek) with o|o
  · exact False.elim (gk (m.trans o.symm))
  · obtain ⟨p,q⟩ := rLegSame _ _ hd _ _ ht _ _ _ _ _ ha hg r w my mz m.symm
    exact ⟨q,Or.inl ⟨p,(rLegSame _ _ hd _ _ ht _ _ _ _ _ hc hk s v my mz o.symm).1⟩⟩
  · obtain ⟨p,q⟩ := rLegSame _ _ hd _ _ ht _ _ _ _ _ ha hk r v my mz o.symm
    exact ⟨q,Or.inr ⟨p,(rLegSame _ _ hd _ _ ht _ _ _ _ _ hc hg s w my mz m.symm).1⟩⟩
  exact False.elim (gk (m.trans o.symm))
theorem rStartMark (t h : Nat → V) (p : V → Bool) (x y : V) (ps : PairsPth) (w : chainPth t h p y x ps) (m : p y=true) : p x=true := by
  cases ps with
  | nil => rw [show x=y from w,m]
  | cons d ps =>
    obtain ⟨_,r,_,_⟩ := w
    exact r.2.2.1
theorem rLocate (t h : Nat → V) (p : V → Bool) (x y : V) (ps : PairsPth) (w : chainPth t h p y x ps) (my : p y=true) (i : Nat) (hi : i∈bothPth ps) (m : p (t i)=true) : ∃ d∈ps, ∃ z, legPth t h p (t i) z d.1 ∧ legPth t h p (t i) z d.2 ∧ p z=true := by
  induction ps generalizing x with
  | nil => contradiction
  | cons d ps ih =>
    rcases d with ⟨a,c⟩
    obtain ⟨z,r,s,k⟩ := w
    have mz := rStartMark _ _ _ _ _ _ k my
    rw [bothPth] at hi
    rcases List.mem_append.mp hi with ha|hc
    · rw [rLegMarked _ _ _ _ _ _ r i ha m]
      exact ⟨(a,c),by simp,z,r,s,mz⟩
    rcases List.mem_append.mp hc with hc|g
    · rw [rLegMarked _ _ _ _ _ _ s i hc m]
      exact ⟨(a,c),by simp,z,r,s,mz⟩
    obtain ⟨d,hd,k⟩ := ih _ k g
    exact ⟨d,by simp [hd],k⟩
theorem rForkInside (ps : PairsPth) (u : Block) (du : u.Nodup) (p : u.Perm (bothPth ps)) (d : PairPth) (hd : d∈ps) : (d.1++d.2)⊆u ∧ (d.1++d.2).Nodup := by
  obtain ⟨a,c,r⟩ := List.append_of_mem hd
  subst ps
  rcases d with ⟨v,w⟩
  rw [rBothAppend,bothPth,← List.append_assoc v] at p
  exact ⟨fun i hi => p.mem_iff.mpr (by simp only [List.mem_append] at hi ⊢; grind),
    (List.nodup_append.mp (List.nodup_append.mp (du.perm p)).2.1).1⟩
theorem rSmallAsymm (a c : Block) (m : rSmall a c) (k : rSmall c a) : False := by
  obtain ⟨i,hi,e⟩ := m
  obtain ⟨j,hj,g⟩ := k
  exact Nat.lt_asymm (e _ hj) (g _ hi)
theorem rBlueUnique (ds : DShape) (u : Block) (hd : ds∈dShapes u.length u u) (lim : ∀ v : DVert ds, v.val.1.length≤2) (t h : Nat → DVert ds) (ht : dInc ds Prod.fst t) (x y : DVert ds) (my : rMark y=true) (ps qs : PairsPth) (w : chainPth t h rMark y x ps) (v : chainPth t h rMark y x qs) (sp : bothPth ps⊆u) (sq : bothPth qs⊆u) (dp : (bothPth ps).Nodup) (dq : (bothPth qs).Nodup) (ap : ∀ d∈ps, rSmall d.1 d.2) (aq : ∀ d∈qs, rSmall d.1 d.2) (len : (bothPth ps).length=(bothPth qs).length) : ps=qs := by
  induction ps generalizing x qs with
  | nil =>
    cases qs with
    | nil => rfl
    | cons d qs =>
      obtain ⟨i,hi,_⟩ := aq d (by simp)
      have := List.length_pos_of_mem hi
      change 0=(d.1++(d.2++bothPth qs)).length at len
      simp only [List.length_append] at len
      omega
  | cons d ps ih =>
    rcases d with ⟨a,c⟩
    have ma : rSmall a c := ap (a,c) (by simp)
    cases qs with
    | nil =>
      obtain ⟨i,hi,_⟩ := ma
      have := List.length_pos_of_mem hi
      change (a++(c++bothPth ps)).length=0 at len
      simp only [List.length_append] at len
      omega
    | cons e qs =>
      rcases e with ⟨g,k⟩
      have mg : rSmall g k := aq (g,k) (by simp)
      obtain ⟨z,r,s,o⟩ := w
      obtain ⟨z',r',s',o'⟩ := v
      rw [bothPth,← List.append_assoc] at sp dp
      rw [bothPth,← List.append_assoc] at sq dq
      obtain ⟨da,dps,_⟩ := List.nodup_append.mp dp
      obtain ⟨dg,dqs,_⟩ := List.nodup_append.mp dq
      have sa : a++c⊆u := fun i hi => sp (List.mem_append.mpr (Or.inl hi))
      have sg : g++k⊆u := fun i hi => sq (List.mem_append.mpr (Or.inl hi))
      obtain ⟨ez,eq⟩ := rFork _ _ hd lim t h ht _ _ _ _ _ _ _ sa sg da dg r s r' s'
        (rStartMark _ _ _ _ _ _ o my) (rStartMark _ _ _ _ _ _ o' my)
      subst z'
      rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · have sub (ws) (p : a++c++bothPth ws⊆u) : bothPth ws⊆u :=
          fun i hi => p (List.mem_append.mpr (Or.inr hi))
        have e := ih z qs o o' (sub _ sp) (sub _ sq) dps dqs
          (fun i hi => ap _ (by simp [hi])) (fun i hi => aq _ (by simp [hi]))
          (by simpa [bothPth] using len)
        rw [e]
      exact False.elim (rSmallAsymm _ _ ma mg)
theorem rRedRoot [NeZero n] (b : Times) (ds : DShape) (u : Block) (hd : ds∈dShapes u.length u u) (du : u.Nodup) (lim : ∀ v : DVert ds, v.val.1.length≤2) (t h : Nat → DVert ds) (ht : dInc ds Prod.fst t) (x y : DVert ds) (a c g k : Block) (ps qs : PairsPth) (p : u.Perm (bothPth ((a,c)::ps))) (q : u.Perm (bothPth ((g,k)::qs))) (ra : wtPth b c=wtPth b a+n) (rg : wtPth b k=wtPth b g+n) (blue : bluePth b qs) (w : chainPth t h rMark x x ((a,c)::ps)) (v : chainPth t h rMark y y ((g,k)::qs)) : a=g ∧ c=k ∧ x=y := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨sa,da⟩ := rForkInside _ _ du p (a,c) (by simp)
  obtain ⟨z,r,s,o⟩ := w
  obtain ⟨i,e⟩ := rLegFirst _ _ _ _ _ _ r
  have hx := r.2.2.1
  have hy : rMark y=true := by
    obtain ⟨_,r',_,_⟩ := v
    exact r'.2.2.1
  have hi : a.headD 0∈bothPth ((g,k)::qs) :=
    q.mem_iff.mp (sa (List.mem_append.mpr (Or.inl i)))
  obtain ⟨d,hd',z',u',v',mz⟩ :=
    rLocate _ _ _ _ _ _ v hy _ hi (by rw [e,hx])
  rw [e] at u' v'
  obtain ⟨sg,dg⟩ := rForkInside _ _ du q d hd'
  obtain ⟨_,eq⟩ := rFork _ _ hd lim t h ht x z z' a c d.1 d.2 sa sg da dg r s u' v'
    (rStartMark _ _ _ _ _ _ o hx) mz
  rcases List.mem_cons.mp hd' with rfl|m
  · change (a=g ∧ c=k) ∨ (a=k ∧ c=g) at eq
    rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · obtain ⟨_,r',_,_⟩ := v
      exact ⟨rfl,rfl,e.symm.trans (rLegFirst _ _ _ _ _ _ r').2⟩
    omega
  have eb := blue _ m
  rcases eq with ⟨l,j⟩|⟨l,j⟩ <;> rw [l,j] at ra <;> omega
theorem rCodeUnique [NeZero n] (b : Times) (u : Block) (ds : DShape) (hd : ds∈dShapes u.length u u) (du : u.Nodup) (lim : ∀ v : DVert ds, v.val.1.length≤2) (ps qs : PairsPth) (cp : rCode b n u ps) (cq : rCode b n u qs) (p : rDraw ds ps) (q : rDraw ds qs) : ps=qs := by
  obtain ⟨t,h,ht,hh,x,w⟩ := p
  obtain ⟨t',h',ht',hh',y,w'⟩ := q
  obtain ⟨tp,hp,_⟩ := dShape_data _ _ _ _ hd
  have same : sameOnPth (bothPth qs) t' h' t h := by
    intro i hi
    have sub := cq.1.mem_iff.mpr hi
    exact ⟨rIncAgree _ _ _ tp _ _ ht' ht i sub,rIncAgree _ _ _ hp _ _ hh' hh i sub⟩
  have v := rMoveChain _ _ _ _ _ _ _ w' same
  obtain ⟨pa,_,a,c,ls,rfl,ra,_,sp⟩ := cp
  obtain ⟨pg,_,g,k,rs,rfl,rg,br,sq⟩ := cq
  obtain ⟨rfl,rfl,rfl⟩ := rRedRoot _ _ _ hd du lim t h ht _ _ _ _ _ _ _ _
    pa pg ra rg br w v
  obtain ⟨z,r,s,o⟩ := w
  obtain ⟨z',r',_,o'⟩ := v
  have hx := r.2.2.1
  have ha : a⊆u := fun i hi => pa.mem_iff.mpr (by simp [bothPth,hi])
  have ez := (rLegSame _ _ hd t h ht _ _ _ _ _ ha ha r r'
    (rStartMark _ _ _ _ _ _ o hx) (rStartMark _ _ _ _ _ _ o' hx) rfl).2
  subst z'
  rw [bothPth,← List.append_assoc] at pa pg
  have dl := (List.nodup_append.mp (du.perm pa)).2.1
  have dr := (List.nodup_append.mp (du.perm pg)).2.1
  have len := pa.symm.length_eq.trans pg.length_eq
  have eq := rBlueUnique _ _ hd lim t h ht _ _ hx ls rs o o'
    (fun i hi => pa.mem_iff.mpr (List.mem_append.mpr (Or.inr hi)))
    (fun i hi => pg.mem_iff.mpr (List.mem_append.mpr (Or.inr hi))) dl dr sp sq
    (by simpa only [List.length_append,Nat.add_right_inj] using len)
  rw [eq]
end Circle
namespace Circle
variable {V W : Type} {n : Nat} [NeZero n]
def drawFibres (t h : Nat → V) (u v : Block) (ds : DShape) :=
  ∀ w∈ds, ∃ z : V, (∀ i, i∈w.1 ↔ i∈u ∧ t i=z) ∧ (∀ i, i∈w.2 ↔ i∈v ∧ h i=z)
theorem drawPerm_filter (t h : Nat → V) (u v : Block) (p : (u.map t).Perm (v.map h)) (q : V → Bool) : ((u.filter fun i => q (t i)).map t).Perm ((v.filter fun i => q (h i)).map h) := by
  simpa only [List.filter_map,Function.comp_def] using p.filter q
theorem drawShape_exists (t h : Nat → V) (k : Nat) (u v : Block) (lk : u.length ≤ k) (p : (u.map t).Perm (v.map h)) : ∃ ds∈dShapes k u v, drawFibres t h u v ds := by
  classical
  have emp (s : Block) (q : (([]:Block).map t).Perm (s.map h)) : s=[] := by
    have e := q.length_eq
    simpa using e.symm
  induction k generalizing u v with
  | zero =>
    have : u=[] := List.length_eq_zero_iff.mp (by omega)
    subst u
    exact ⟨[],by simp [dShapes,emp _ p],by simp [drawFibres]⟩
  | succ k ih =>
    cases u with
    | nil => exact ⟨[],by simp [dShapes,emp _ p],by simp [drawFibres]⟩
    | cons a u =>
      let q := fun z => decide (z=t a)
      let A := u.filter fun i => q (t i)
      let B := v.filter fun i => q (h i)
      let C := u.filter fun i => !q (t i)
      let D := v.filter fun i => !q (h i)
      have qa : q (t a)=true := by simp [q]
      have len : A.length+1 = B.length := by
        have l := (drawPerm_filter _ _ _ _ p q).length_eq
        simpa only [List.filter_cons,qa,ite_true,List.length_map,List.length_cons] using l
      have cp : (C.map t).Perm (D.map h) := by
        simpa only [List.filter_cons,qa,Bool.not_true,Bool.false_eq_true,ite_false] using
          drawPerm_filter _ _ _ _ p (fun z => !q z)
      have lc : C.length ≤ u.length := List.length_filter_le _ _
      obtain ⟨ds,hd,hf⟩ := ih C D (by simp at lk; omega) cp
      refine ⟨(a::A,B)::ds,?_,?_⟩
      · rw [dShapes]
        refine List.mem_flatMap.mpr ⟨(A,C),dCut_filter _ _,List.mem_flatMap.mpr
          ⟨(B,D),dCut_filter _ _,?_⟩⟩
        simp only [len,ite_true]
        exact List.mem_map.mpr ⟨_,hd,rfl⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl|hw
        · refine ⟨t a,?_,?_⟩
          · intro i
            by_cases e : i=a <;> simp [A,q,e]
          · intro i; simp [B,q]
        obtain ⟨z,f,g⟩ := hf _ hw
        obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ ((dShape_data _ _ _ _ hd).2.2 _ hw).1
        have ne : z≠t a := by
          obtain ⟨e,eq⟩ := (f i).mp hi
          simpa [C,q,eq] using (List.mem_filter.mp e).2
        refine ⟨z,?_,?_⟩
        · intro i
          rw [f]
          by_cases e : t i=z
          · have ni : i≠a := by rintro rfl; exact ne e.symm
            simp [C,q,ni,e,ne]
          · simp [e]
        · intro i
          rw [g]
          by_cases e : h i=z <;> simp [D,q,e,ne]
theorem drawFibres_drop (t h : Nat → V) (u v : Block) (w : DVtx) (ds : DShape) (f : drawFibres t h u v (w::ds)) (r s : Block) (a : r.Perm (ds.flatMap Prod.fst)) (b : s.Perm (ds.flatMap Prod.snd)) (ur : r⊆u) (vs : s⊆v) : drawFibres t h r s ds := by
  intro z hz
  obtain ⟨x,l,g⟩ := f z (by simp [hz])
  exact ⟨x,fun i => ⟨fun hi => ⟨a.mem_iff.mpr (List.mem_flatMap.mpr ⟨z,hz,hi⟩),
    ((l i).mp hi).2⟩,fun e => (l i).mpr ⟨ur e.1,e.2⟩⟩,
    fun i => ⟨fun hi => ⟨b.mem_iff.mpr (List.mem_flatMap.mpr ⟨z,hz,hi⟩),
    ((g i).mp hi).2⟩,fun e => (g i).mpr ⟨vs e.1,e.2⟩⟩⟩
theorem drawShape_unique (t h : Nat → V) (k : Nat) (u v : Block) (du : u.Nodup) (dv : v.Nodup) (ds es : DShape) (hd : ds∈dShapes k u v) (he : es∈dShapes k u v) (fd : drawFibres t h u v ds) (fe : drawFibres t h u v es) : ds=es := by
  have emp (j : Nat) (s : Block) (z : DShape) (m : z∈dShapes j [] s) : z=[] := by
    by_cases e : s=[] <;> simp [dShapes,e] at m
    exact m
  induction k generalizing u v ds es with
  | zero =>
    cases u with
    | nil => exact (emp _ _ _ hd).trans (emp _ _ _ he).symm
    | cons => simp [dShapes] at hd
  | succ k ih =>
    cases u with
    | nil => exact (emp _ _ _ hd).trans (emp _ _ _ he).symm
    | cons a u =>
      simp only [dShapes,List.mem_flatMap] at hd he
      obtain ⟨p,hp,q,hq,hd⟩ := hd
      obtain ⟨r,hr,s,hs,he⟩ := he
      split at hd <;> try (simp at hd; done)
      split at he <;> try (simp at he; done)
      obtain ⟨ls,hl,rfl⟩ := List.mem_map.mp hd
      obtain ⟨ms,hm,rfl⟩ := List.mem_map.mp he
      obtain ⟨x,px,qx⟩ := fd (a::p.1,q.1) (by simp)
      obtain ⟨y,ry,sy⟩ := fe (a::r.1,s.1) (by simp)
      have eq : x=y := ((px a).mp (by simp)).2.symm.trans ((ry a).mp (by simp)).2
      subst y
      obtain ⟨ha,nu⟩ := List.nodup_cons.mp du
      have aux (z : Block) (m g : Block × Block) (n : z.Nodup)
          (l : m∈cuts z) (j : g∈cuts z) (e : ∀ i∈z, i∈m.1 ↔ i∈g.1) : m=g := by
        let c := dFlag m.1
        have d : m=(z.filter c,z.filter fun i => !c i) :=
          dCut_eq z m c l (fun _ hi => by simp [c,dFlag,hi])
            (fun i hi => by simp [c,dFlag,dCut_disjoint _ _ l n i hi])
        refine d.trans (dCut_eq z g c j ?_ ?_).symm
        · intro i hi
          have hz := (dCut_perm _ _ j).symm.subset (List.mem_append.mpr (.inl hi))
          simp [c,dFlag,(e i hz).mpr hi]
        · intro i hi
          have hz := (dCut_perm _ _ j).symm.subset (List.mem_append.mpr (.inr hi))
          simp [c,dFlag,e i hz,dCut_disjoint _ _ j n i hi]
      have pr : p=r := by
        apply aux _ _ _ nu hp hr
        intro i hi
        have ni : i≠a := by rintro rfl; contradiction
        simpa [ni] using (px i).trans (ry i).symm
      have qs := aux _ _ _ dv hq hs (fun i _ => (qx i).trans (sy i).symm)
      subst r s
      have cp := dCut_perm u p hp
      have cq := dCut_perm v q hq
      have au : p.2⊆a::u := fun _ hi => List.mem_cons_of_mem _
        (cp.symm.subset (List.mem_append.mpr (.inr hi)))
      have av : q.2⊆v := fun _ hi => cq.symm.subset (List.mem_append.mpr (.inr hi))
      obtain ⟨ul,vl,_⟩ := dShape_data _ _ _ _ hl
      obtain ⟨um,vm,_⟩ := dShape_data _ _ _ _ hm
      exact congrArg (_::·) (ih _ _ (List.nodup_append.mp (cp.nodup nu)).2.1
        (List.nodup_append.mp (cq.nodup dv)).2.1 _ _ hl hm
        (drawFibres_drop _ _ _ _ _ _ fd _ _ ul vl au av)
        (drawFibres_drop _ _ _ _ _ _ fe _ _ um vm au av))
theorem drawInc_iff (u : Block) (ds : DShape) (hd : ds∈dShapes u.length u u) (t h : Nat → DVert ds) (ht : dInc ds Prod.fst t) (hh : dInc ds Prod.snd h) (v : DVert ds) : (∀ i, i∈v.val.1 ↔ i∈u ∧ t i=v) ∧ (∀ i, i∈v.val.2 ↔ i∈u ∧ h i=v) := by
  obtain ⟨a,b,_⟩ := dShape_data _ _ _ _ hd
  obtain ⟨r,s⟩ := dShape_support _ _ hd _ v.property
  constructor
  · intro i
    refine ⟨fun hi => ⟨r hi,ht v i hi⟩,?_⟩
    rintro ⟨hi,e⟩
    obtain ⟨w,hw,m⟩ := List.mem_flatMap.mp (a.mem_iff.mp hi)
    have eq := (ht ⟨w,hw⟩ i m).symm.trans e
    exact eq ▸ (show i∈(⟨w,hw⟩:DVert ds).val.1 from m)
  · intro i
    refine ⟨fun hi => ⟨s hi,hh v i hi⟩,?_⟩
    rintro ⟨hi,e⟩
    obtain ⟨w,hw,m⟩ := List.mem_flatMap.mp (b.mem_iff.mp hi)
    have eq := (hh ⟨w,hw⟩ i m).symm.trans e
    exact eq ▸ (show i∈(⟨w,hw⟩:DVert ds).val.2 from m)
theorem drawInc_fibres (u : Block) (ds : DShape) (hd : ds∈dShapes u.length u u) (t h : Nat → DVert ds) (ht : dInc ds Prod.fst t) (hh : dInc ds Prod.snd h) : drawFibres t h u u ds := by
  intro v hv
  exact ⟨⟨v,hv⟩,drawInc_iff _ _ hd _ _ ht hh ⟨v,hv⟩⟩
theorem drawLift (u : Block) (ds : DShape) (hd : ds∈dShapes u.length u u) (du : u.Nodup) (ne : u≠[]) (t h : Nat → V) (cov : drawFibres t h u u ds) : ∃ f : V → DVert ds, dInc ds Prod.fst (f ∘ t) ∧ dInc ds Prod.snd (f ∘ h) ∧ ∀ i∈u, ∀ j∈u, f (t i)=f (t j) → t i=t j := by
  classical
  obtain ⟨p,_,g⟩ := dShape_data _ _ _ _ hd
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨v,hv,_⟩ := List.mem_flatMap.mp (p.mem_iff.mp ha)
  let γ := fun w : DVert ds => Classical.choose (cov w.val w.property)
  have ok (w : DVert ds) : (∀ i, i∈w.val.1 ↔ i∈u ∧ t i=γ w) ∧
      (∀ i, i∈w.val.2 ↔ i∈u ∧ h i=γ w) := Classical.choose_spec (cov w.val w.property)
  have inj (w z : DVert ds) (e : γ w=γ z) : w=z := by
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ (g _ w.property).1
    have m := ((ok w).1 i).mp hi
    have k := ((ok z).1 i).mpr ⟨m.1,m.2.trans e⟩
    exact Subtype.ext (dInc_unique ds Prod.fst (p.nodup du) _ _ w.property z.property _ hi k)
  let f := fun y => if e : ∃ w, γ w=y then Classical.choose e else (⟨v,hv⟩ : DVert ds)
  have ret (w : DVert ds) : f (γ w)=w := by
    have e : ∃ z, γ z=γ w := ⟨_,rfl⟩
    simp only [f,e,dite_eq_left]
    exact inj _ _ (Classical.choose_spec e)
  have e (i) (m : i∈u) : γ (f (t i)) = t i := by
    obtain ⟨w,hw,hi⟩ := List.mem_flatMap.mp (p.mem_iff.mp m)
    rw [(((ok ⟨w,hw⟩).1 i).mp hi).2,ret]
  refine ⟨f,?_,?_,?_⟩
  · intro w i hi
    simp only [Function.comp_def,(((ok w).1 i).mp hi).2,ret]
  · intro w i hi
    simp only [Function.comp_def,(((ok w).2 i).mp hi).2,ret]
  · intro i hi j hj eq
    rw [← e i hi,← e j hj,eq]
theorem drawTrace_map (t h : Nat → V) (f : V → W) (x y : V) (v : Block) (tr : traceWalk t h x v y) : traceWalk (f ∘ t) (f ∘ h) (f x) v (f y) := by
  induction v generalizing x with
  | nil => exact congrArg f (show x=y from tr)
  | cons i v ih =>
    rw [traceWalk] at tr
    exact ⟨congrArg f tr.1,ih _ tr.2⟩
theorem drawTrace_const (t h : Nat → V) (x y : V) (v : Block) (tr : traceWalk t h x v y) (f : V → Bool) (a : ∀ i∈v, f (t i)=f (h i)) : ∀ i∈v, f (t i)=f x := by
  induction v generalizing x with
  | nil => simp
  | cons b v ih =>
    rw [traceWalk] at tr
    intro i hi
    rcases List.mem_cons.mp hi with rfl|m
    · rw [tr.1]
    · rw [ih _ tr.2 (fun i hi => a i (by simp [hi])) i m,tr.1,a b (by simp)]
theorem drawGraph_conn (u : Block) (ds : DShape) (hd : ds∈dShapes u.length u u) (t h : Nat → DVert ds) (ht : dInc ds Prod.fst t) (hh : dInc ds Prod.snd h) (v : Block) (perm : u.Perm v) (x : DVert ds) (tr : traceWalk t h x v x) : dConn u ds := by
  intro c mono i hi j hj
  let f := fun w : DVert ds => Classical.choose (mono w.val w.property)
  have ok (w : DVert ds) : dSame c w.val.1 (f w) ∧ dSame c w.val.2 (f w) :=
    Classical.choose_spec (mono w.val w.property)
  have a (k) (m : k∈u) : c k=f (t k) ∧ c k=f (h k) := by
    have p := drawInc_iff _ _ hd _ _ ht hh
    exact ⟨(ok _).1 k (((p (t k)).1 k).mpr ⟨m,rfl⟩),
      (ok _).2 k (((p (h k)).2 k).mpr ⟨m,rfl⟩)⟩
  have z := drawTrace_const _ _ _ _ _ tr f (fun k hk =>
    (a k (perm.symm.subset hk)).1.symm.trans (a k (perm.symm.subset hk)).2)
  rw [(a i hi).1,(a j hj).1,z i (perm.subset hi),z j (perm.subset hj)]
theorem drawConstruct (b : Times) (u : Block) (du : u.Nodup) (v : Block) (perm : u.Perm v) (ne : v≠[]) (t h : Nat → SitePth n) (x : SitePth n) (tr : traceWalk t h x v x) (q : respects t h (fun i => Fin.ofNat n (b i)) Prod.fst) : ∃ ds∈dShapes u.length u u, dConn u ds ∧ dOK n b ds ∧ ∃ f : SitePth n → DVert ds, dInc ds Prod.fst (f ∘ t) ∧ dInc ds Prod.snd (f ∘ h) ∧ ∀ i∈u, ∀ j∈u, f (t i)=f (t j) → t i=t j := by
  have bal : balanced t h u := by
    intro g
    rw [flux_perm _ _ _ _ perm,flux_trace _ _ _ _ _ _ tr,Int.sub_self]
  have p : (u.map t).Perm (u.map h) := by
    apply List.perm_iff_count.mpr
    intro z
    have e := (balance_counts t h u).mp bal z
    rw [out_count_eq,out_count_eq] at e
    omega
  obtain ⟨ds,hd,cov⟩ := drawShape_exists t h _ u u (Nat.le_refl _) p
  have nu : u≠[] := by
    intro e
    apply ne
    exact List.length_eq_zero_iff.mp (by rw [← perm.length_eq,e]; rfl)
  obtain ⟨f,ht,hh,inj⟩ := drawLift u ds hd du nu t h cov
  refine ⟨ds,hd,drawGraph_conn _ _ hd _ _ ht hh _ perm _ (drawTrace_map _ _ f _ _ _ tr),
    ⟨fun i => (t i).1,?_⟩,f,ht,hh,inj⟩
  intro w hw
  obtain ⟨z,r,s⟩ := cov w hw
  refine ⟨z.1,fun i hi => congrArg Prod.fst ((r i).mp hi).2,?_⟩
  intro i hi
  exact (q i).symm.trans (congrArg Prod.fst ((s i).mp hi).2)
theorem drawTrace_sync (t h : Nat → V) (r s : Nat → W) (f : V → W) (l : Block) (x y : V) (z w : W) (p : traceWalk t h x l y) (q : traceWalk r s z l w) (a : ∀ i∈l, f (t i)=r i) (e : f y=w) : f x=z ∧ ∀ i∈l, f (h i)=s i := by
  induction l generalizing x z with
  | nil =>
    have i : x=y := p
    have j : z=w := q
    simp [i,j,e]
  | cons i l ih =>
    rw [traceWalk] at p q
    obtain ⟨k,g⟩ := ih _ _ p.2 q.2 (fun j hj => a j (by simp [hj]))
    refine ⟨by rw [p.1,q.1,a i (by simp)],?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|m
    · exact k
    · exact g _ m
theorem drawAlign (u : Block) (ds es : DShape) (hd : ds∈dShapes u.length u u) (t : Nat → DVert ds) (r : Nat → DVert es) (ht : dInc ds Prod.fst t) (eq : ∀ i∈u, ∀ j∈u, t i=t j ↔ r i=r j) : ∃ f : DVert ds → DVert es, (∀ v w, f v=f w → v=w) ∧ ∀ i∈u, f (t i)=r i := by
  have all (v : DVert ds) : ∃ i∈u, t i=v := by
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ ((dShape_data _ _ _ _ hd).2.2 _ v.property).1
    exact ⟨i,(dShape_support _ _ hd _ v.property).1 hi,ht _ _ hi⟩
  let g := fun v => Classical.choose (all v)
  have m (v) : g v∈u ∧ t (g v)=v := Classical.choose_spec (all v)
  refine ⟨fun v => r (g v),?_,?_⟩
  · intro v w e
    exact (m v).2.symm.trans (((eq _ (m v).1 _ (m w).1).mpr e).trans (m w).2)
  · intro i hi
    exact (eq _ (m _).1 _ hi).mp (m (t i)).2
theorem drawSame (u v : Block) (du : u.Nodup) (perm : u.Perm v) (ne : v≠[]) (ds es : DShape) (hd : ds∈dShapes u.length u u) (he : es∈dShapes u.length u u) (t h : Nat → DVert ds) (r s : Nat → DVert es) (ht : dInc ds Prod.fst t) (hh : dInc ds Prod.snd h) (hr : dInc es Prod.fst r) (hs : dInc es Prod.snd s) (eq : ∀ i∈u, ∀ j∈u, t i=t j ↔ r i=r j) (x : DVert ds) (y : DVert es) (p : traceWalk t h x v x) (q : traceWalk r s y v y) : ds=es := by
  obtain ⟨f,inj,a⟩ := drawAlign u ds es hd t r ht eq
  have e : f x=y := by
    cases v with
    | nil => contradiction
    | cons i v =>
      rw [traceWalk] at p q
      rw [p.1,q.1,a i (perm.symm.subset (by simp))]
  have g := (drawTrace_sync t h r s f v _ _ _ _ p q
    (fun i hi => a i (perm.symm.subset hi)) e).2
  apply drawShape_unique r s _ _ _ du du _ _ hd he _ (drawInc_fibres _ _ he _ _ hr hs)
  intro w hw
  let z : DVert ds := ⟨w,hw⟩
  obtain ⟨l,k⟩ := drawInc_iff _ _ hd _ _ ht hh z
  refine ⟨f z,?_,?_⟩
  · intro i
    change i∈z.val.1 ↔ _
    rw [l]
    exact ⟨fun m => ⟨m.1,(a _ m.1).symm.trans (congrArg f m.2)⟩,
      fun m => ⟨m.1,inj _ _ ((a _ m.1).trans m.2)⟩⟩
  · intro i
    change i∈z.val.2 ↔ _
    rw [k]
    exact ⟨fun m => ⟨m.1,(g _ (perm.subset m.1)).symm.trans (congrArg f m.2)⟩,
      fun m => ⟨m.1,inj _ _ ((g _ (perm.subset m.1)).trans m.2)⟩⟩
theorem drawSimple_unique (u v : Block) (du : u.Nodup) (perm : u.Perm v) (ds es : DShape) (hd : ds∈dShapes u.length u u) (he : es∈dShapes u.length u u) (d : rSimple ds v) (e : rSimple es v) : ds=es := by
  obtain ⟨t,h,ht,hh,ne,dt,x,p⟩ := d
  obtain ⟨r,s,hr,hs,_,dr,y,q⟩ := e
  refine drawSame u v du perm ne _ _ hd he _ _ _ _ ht hh hr hs ?_ _ _ p q
  intro i hi j hj
  exact ⟨fun e => congrArg r (injectTailPth _ _ dt _ _ (perm.subset hi) (perm.subset hj) e),
    fun e => congrArg t (injectTailPth _ _ dr _ _ (perm.subset hi) (perm.subset hj) e)⟩
theorem drawTails_nd (u : Block) (ds : DShape) (hd : ds∈dShapes u.length u u) (du : u.Nodup) (v : DVert ds) : v.val.1.Nodup := by
  have h := (dShape_data _ _ _ _ hd).1.nodup du
  obtain ⟨l,r,e⟩ := List.append_of_mem v.property
  rw [e,List.flatMap_append,List.flatMap_cons] at h
  exact (List.nodup_append.mp (List.nodup_append.mp h).2.1).1
theorem drawSimple_weight (u v : Block) (du : u.Nodup) (perm : u.Perm v) (ds : DShape) (hd : ds∈dShapes u.length u u) (d : rSimple ds v) : dProd ds=1 := by
  obtain ⟨t,h,ht,_,_,dt,_⟩ := d
  have one (w : DVtx) (hw : w∈ds) : w.1.length=1 := by
    let z : DVert ds := ⟨w,hw⟩
    have nd := drawTails_nd u ds hd du z
    have sub := (dShape_support _ _ hd w hw).1
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ ((dShape_data _ _ _ _ hd).2.2 w hw).1
    have eq (j) (hj : j∈w.1) : j=i := injectTailPth _ _ dt _ _
      (perm.subset (sub hj)) (perm.subset (sub hi)) ((ht z j hj).trans (ht z i hi).symm)
    exact (extPth w.1 [i] nd (by simp) (fun j => by
      simp only [List.mem_singleton]
      exact ⟨eq j,fun e => e.symm ▸ hi⟩)).length_eq
  have all (l : DShape) (a : ∀ w∈l, w.1.length=1) : dProd l=1 := by
    induction l with
    | nil => rfl
    | cons w l ih =>
      change dWeight w.1.length * dProd l=1
      rw [a w (by simp),ih (fun x hx => a x (by simp [hx]))]
      rfl
  exact all ds one
theorem drawSimple (b : Times) (u v : Block) (du : u.Nodup) (perm : u.Perm v) (ne : v≠[]) (zero : n ∣ (u.map b).sum) : ∃ ds∈dShapes u.length u u, dConn u ds ∧ dOK n b ds ∧ rSimple ds v ∧ dProd ds=1 := by
  have d := perm.nodup du
  have mv : n ∣ wtPth b v := by
    unfold wtPth
    rw [← time_weight b u v perm]
    exact zero
  let x : SitePth n := (0,v.headD 0)
  have ex : x.1=x.1+Fin.ofNat n (wtPth b v) := by
    rw [show Fin.ofNat n (wtPth b v)=0 from Fin.ext (Nat.dvd_iff_mod_eq_zero.mp mv),Fin.add_zero]
  obtain ⟨t,h,r,_,tr,tail⟩ := drawLegPth b v d ne x x ex
    (fun _ => ((0:Fin n),0)) (fun i => (0+Fin.ofNat n (b i),0)) (fun _ => rfl)
  have idt (i) (hi : i∈v) : (t i).2=i := by
    cases v with
    | nil => contradiction
    | cons a v =>
      rcases List.mem_cons.mp hi with rfl|m
      · rw [← (show x=t i ∧ _ from tr).1]; rfl
      · exact tail i m
  obtain ⟨ds,hd,con,ok,f,ht,hh,inj⟩ := drawConstruct b u du v perm ne t h x tr r
  have df : (v.map (f ∘ t)).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj ij
    rw [List.getElem_map,List.getElem_map]
    simp only [List.length_map] at hi hj
    intro e
    have a := List.getElem_mem (l:=v) hi
    have c := List.getElem_mem (l:=v) hj
    have k := inj _ (perm.symm.subset a) _ (perm.symm.subset c) e
    have eq := (idt _ a).symm.trans ((congrArg Prod.snd k).trans (idt _ c))
    exact (List.pairwise_iff_getElem.mp d _ _ hi hj ij) eq
  have simple : rSimple ds v :=
    ⟨_,_,ht,hh,ne,df,_,drawTrace_map t h f x x v tr⟩
  exact ⟨ds,hd,con,ok,simple,drawSimple_weight _ _ du perm _ hd simple⟩
def drawSingles (r : Block) : Blocks := r.map fun i => [i]
def drawParts : PairsPth → Blocks
  | [] => []
  | (a,c)::ps =>
      [a.headD 0,c.headD 0]::(drawSingles (a.tail++c.tail) ++ drawParts ps)
theorem drawSingles_flat (r : Block) : (drawSingles r).flatten=r := by
  induction r <;> simp_all [drawSingles]
theorem drawParts_perm (ps : PairsPth) (ne : ∀ d∈ps, d.1≠[] ∧ d.2≠[]) : (bothPth ps).Perm (drawParts ps).flatten := by
  induction ps with
  | nil => exact .refl _
  | cons d ps ih =>
    rcases d with ⟨a,c⟩
    obtain ⟨na,nc⟩ := ne (a,c) (by simp)
    have tail := ih (fun i hi => ne _ (by simp [hi]))
    cases a with
    | nil => contradiction
    | cons i a =>
      cases c with
      | nil => contradiction
      | cons j c =>
        simp only [drawParts,List.headD_cons,List.tail_cons,List.flatten_cons,List.flatten_append,
          drawSingles_flat,bothPth,List.cons_append,List.nil_append,List.append_assoc]
        exact (List.perm_middle.trans ((tail.append_left c).append_left a |>.cons j)).cons i
theorem drawParts_ne (ps : PairsPth) : ∀ r∈drawParts ps, r≠[] := by
  induction ps with
  | nil => simp [drawParts]
  | cons d ps ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · simp
    rcases List.mem_append.mp hr with hs|h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
      simp
    exact ih _ h
theorem drawParts_weight (ps : PairsPth) : ((drawParts ps).map (fun r => dWeight r.length)).prod = (-1:Int)^ps.length := by
  have single (l : Block) :
      ((drawSingles l).map (fun r => dWeight r.length)).prod = 1 := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      change (1:Int) * ((drawSingles l).map (fun r => dWeight r.length)).prod = 1
      rw [Int.one_mul,ih]
  induction ps with
  | nil => rfl
  | cons d ps ih =>
    simp only [drawParts,List.map_cons,List.prod_cons,List.map_append,List.prod_append,
      single,ih,Int.one_mul,List.length_cons,Int.pow_succ]
    exact Int.mul_comm _ _
theorem drawPart_sub (l : Blocks) (u : Block) (p : u.Perm l.flatten)
    (w : Block) (hw : w∈l) : w⊆u :=
  fun _ hi => p.symm.subset (List.mem_flatten.mpr ⟨_,hw,hi⟩)
theorem drawPart_nd (l : Blocks) (u : Block) (p : u.Perm l.flatten) (du : u.Nodup) (w : Block) (hw : w∈l) : w.Nodup := by
  have h := p.nodup du
  obtain ⟨r,s,e⟩ := List.append_of_mem hw
  rw [e,List.flatten_append,List.flatten_cons] at h
  exact (List.nodup_append.mp (List.nodup_append.mp h).2.1).1
theorem drawPart_dis (l : Blocks) (u : Block) (p : u.Perm l.flatten) (du : u.Nodup) (w z : Block) (hw : w∈l) (hz : z∈l) (i : Nat) (a : i∈w) (b : i∈z) : w=z := by
  have h := p.nodup du
  clear p du
  induction l with
  | nil => simp at hw
  | cons v l ih =>
    rw [List.flatten_cons] at h
    obtain ⟨_,nd,d⟩ := List.nodup_append.mp h
    rcases List.mem_cons.mp hw with rfl|k <;> rcases List.mem_cons.mp hz with rfl|m
    · rfl
    · exact (d i a i (List.mem_flatten.mpr ⟨_,m,b⟩) rfl).elim
    · exact (d i b i (List.mem_flatten.mpr ⟨_,k,a⟩) rfl).elim
    · exact ih k m nd
def drawPartition (u : Block) (l : Blocks) (t : Nat → V) :=
  ∀ w∈l, ∀ i∈w, ∀ j∈u, t j=t i ↔ j∈w
omit [NeZero n] in
theorem drawNamed (ps : PairsPth) (ne : ∀ d∈ps, d.1≠[] ∧ d.2≠[]) (t h : Nat → SitePth n) (x y : SitePth n) (d : drawnPth t h y x ps) : ∀ w∈drawParts ps, ∃ z, dSame t w z ∧ z.2∈w := by
  induction ps generalizing x with
  | nil => simp [drawParts]
  | cons a ps ih =>
    rcases a with ⟨a,c⟩
    obtain ⟨na,nc⟩ := ne (a,c) (by simp)
    obtain ⟨z,p,q,ht,hh,r⟩ := d
    have htail := ih (fun i hi => ne _ (by simp [hi])) z r
    cases a with
    | nil => contradiction
    | cons i a =>
      cases c with
      | nil => contradiction
      | cons j c =>
        rw [traceWalk] at p q
        intro w hw
        simp only [drawParts,List.headD_cons,List.tail_cons,List.mem_cons,List.mem_append] at hw
        rcases hw with rfl|hw|hw
        · refine ⟨t i,?_,by simp [ht i (by simp)]⟩
          simp [dSame,← p.1,← q.1]
        · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hw
          refine ⟨t k,by simp [dSame],?_⟩
          rcases List.mem_append.mp hk with hk|hk
          · simp [ht k (by simp [hk])]
          · simp [hh k hk]
        · exact htail _ hw
omit [NeZero n] in
theorem drawNamed_partition (u : Block) (ps : PairsPth) (du : u.Nodup) (perm : u.Perm (bothPth ps)) (ne : ∀ d∈ps, d.1≠[] ∧ d.2≠[]) (t h : Nat → SitePth n) (x y : SitePth n) (d : drawnPth t h y x ps) : drawPartition u (drawParts ps) t := by
  have p := perm.trans (drawParts_perm ps ne)
  intro w hw i hi j hj
  obtain ⟨z,eq,nm⟩ := drawNamed _ ne _ _ _ _ d w hw
  constructor
  · intro e
    obtain ⟨a,ha,hja⟩ := List.mem_flatten.mp (p.subset hj)
    obtain ⟨v,c,hv⟩ := drawNamed _ ne _ _ _ _ d a ha
    have ev := (c _ hja).symm.trans (e.trans (eq _ hi))
    subst v
    rw [drawPart_dis _ _ p du _ _ hw ha z.2 nm hv]
    exact hja
  · intro m
    exact (eq _ m).trans (eq _ hi).symm
theorem drawPartition_map (u : Block) (l : Blocks) (t : Nat → V) (f : V → W) (p : u.Perm l.flatten) (a : drawPartition u l t) (inj : ∀ i∈u, ∀ j∈u, f (t i)=f (t j) → t i=t j) : drawPartition u l (f ∘ t) := by
  intro w hw i hi j hj
  rw [← a w hw i hi j hj]
  exact ⟨inj j hj i (drawPart_sub _ _ p _ hw hi),congrArg f⟩
def drawSizes {ds : DShape} (l : Blocks) (t : Nat → DVert ds) :=
  ∀ w∈l, ∀ i∈w, (t i).val.1.length=w.length
theorem drawPartition_size (u : Block) (ds : DShape) (hd : ds∈dShapes u.length u u) (du : u.Nodup) (l : Blocks) (p : u.Perm l.flatten) (t h : Nat → DVert ds) (ht : dInc ds Prod.fst t) (hh : dInc ds Prod.snd h) (a : drawPartition u l t) : drawSizes l t := by
  intro w hw i hi
  have e := (drawInc_iff _ _ hd _ _ ht hh (t i)).1
  refine (extPth _ _ (drawTails_nd _ _ hd du (t i)) (drawPart_nd _ _ p du _ hw) ?_).length_eq
  intro j
  rw [e]
  exact ⟨fun m => (a _ hw _ hi _ m.1).mp m.2,
    fun m => ⟨drawPart_sub _ _ p _ hw m,(a _ hw _ hi _ (drawPart_sub _ _ p _ hw m)).mpr m⟩⟩
theorem drawSize_partition (u : Block) (ds : DShape) (hd : ds∈dShapes u.length u u) (du : u.Nodup) (l : Blocks) (p : u.Perm l.flatten) (t : Nat → DVert ds) (ht : dInc ds Prod.fst t) (same : ∀ w∈l, ∀ i∈w, ∀ j∈w, t i=t j) (sizes : drawSizes l t) : drawPartition u l t := by
  intro w hw i hi j hj
  constructor
  · intro e
    have sub : w⊆(t i).val.1 := by
      intro k hk
      obtain ⟨v,hv,kv⟩ := List.mem_flatMap.mp ((dShape_data _ _ _ _ hd).1.subset
        (drawPart_sub _ _ p _ hw hk))
      have ev : (⟨v,hv⟩:DVert ds) = t i :=
        (ht ⟨v,hv⟩ k kv).symm.trans (same _ hw _ hk _ hi)
      exact ev ▸ (show k ∈ (⟨v,hv⟩:DVert ds).val.1 from kv)
    have jv : j∈(t i).val.1 := by
      obtain ⟨v,hv,jv⟩ := List.mem_flatMap.mp ((dShape_data _ _ _ _ hd).1.subset hj)
      have ev : (⟨v,hv⟩:DVert ds) = t i := (ht ⟨v,hv⟩ j jv).symm.trans e
      exact ev ▸ (show j ∈ (⟨v,hv⟩:DVert ds).val.1 from jv)
    obtain ⟨r,q⟩ := dSubset_perm _ _ (drawPart_nd _ _ p du _ hw) sub
    have eq := q.length_eq
    rw [sizes _ hw _ hi,List.length_append] at eq
    have r0 : r=[] := List.length_eq_zero_iff.mp (by omega)
    simpa [r0] using q.subset jv
  · exact fun h => same _ hw _ h _ hi
theorem drawInterior {ds : DShape} (t : Nat → DVert ds) (a : Block) : marksPth t rMark a=[] ↔ ∀ i∈a, (t i).val.1.length<2 := by
  simp only [marksPth,List.filter_eq_nil_iff,List.mem_map]
  constructor
  · intro h i hi
    have := h _ ⟨i,hi,rfl⟩
    simpa [rMark] using this
  · rintro h v ⟨i,hi,rfl⟩
    simpa [rMark] using h i hi
theorem drawChain_sizes (u : Block) (ds : DShape) (hd : ds∈dShapes u.length u u) (t h : Nat → DVert ds) (x y : DVert ds) (ps : PairsPth) (q : chainPth t h rMark y x ps) (lim : ∀ v : DVert ds, v.val.1.length ≤ 2) : drawSizes (drawParts ps) t ∧ ∀ w∈drawParts ps, ∀ i∈w, ∀ j∈w, t i=t j := by
  have nz (v : DVert ds) : 0<v.val.1.length :=
    List.length_pos_iff.mpr ((dShape_data _ _ _ _ hd).2.2 _ v.property).1
  suffices ∀ w∈drawParts ps, ∀ i∈w,
      (t i).val.1.length=w.length ∧ ∀ j∈w, t i=t j from
    ⟨fun w hw i hi => (this w hw i hi).1,fun w hw i hi => (this w hw i hi).2⟩
  induction ps generalizing x with
  | nil => simp [drawParts]
  | cons a ps ih =>
    rcases a with ⟨a,c⟩
    obtain ⟨z,⟨na,ta,mark,ia⟩,⟨nc,tc,_,ic⟩,rest⟩ := q
    have two : x.val.1.length=2 := Nat.le_antisymm (lim x) (of_decide_eq_true mark)
    cases a with
    | nil => contradiction
    | cons i a =>
      cases c with
      | nil => contradiction
      | cons j c =>
        rw [traceWalk] at ta tc
        intro w hw
        simp only [drawParts,List.headD_cons,List.tail_cons,List.mem_cons,List.mem_append] at hw
        rcases hw with rfl|hw|hw
        · simp [← ta.1,← tc.1,two]
        · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hw
          have lt : (t k).val.1.length < 2 := (List.mem_append.mp hk).elim
            ((drawInterior _ _).mp ia k) ((drawInterior _ _).mp ic k)
          have one : (t k).val.1.length=1 := by have := nz (t k); omega
          simp [one]
        · exact ih z rest _ hw
theorem drawChain_partition (u : Block) (ps : PairsPth) (du : u.Nodup) (perm : u.Perm (bothPth ps)) (ds : DShape) (hd : ds∈dShapes u.length u u) (t h : Nat → DVert ds) (ht : dInc ds Prod.fst t) (x : DVert ds) (q : chainPth t h rMark x x ps) (lim : ∀ v : DVert ds, v.val.1.length≤2) : drawPartition u (drawParts ps) t := by
  obtain ⟨sz,same⟩ := drawChain_sizes u ds hd t h x x ps q lim
  have ne := nonemptyPth _ _ _ _ _ _ q
  exact drawSize_partition u ds hd du _ (perm.trans (drawParts_perm _ ne)) t ht same sz
omit [NeZero n] in
theorem drawChain_lift (ds : DShape) (ps : PairsPth) (ne : ∀ d∈ps, d.1≠[] ∧ d.2≠[]) (t h : Nat → SitePth n) (x y : SitePth n) (d : drawnPth t h y x ps) (f : SitePth n → DVert ds) (sizes : drawSizes (drawParts ps) (f ∘ t)) : chainPth (f ∘ t) (f ∘ h) rMark (f y) (f x) ps := by
  induction ps generalizing x with
  | nil => exact congrArg f (show x=y from d)
  | cons a ps ih =>
    rcases a with ⟨a,c⟩
    obtain ⟨na,nc⟩ := ne (a,c) (by simp)
    obtain ⟨z,p,q,_,_,r⟩ := d
    have sz (w) (hw : w∈drawParts ps) := sizes w (by simp [drawParts,hw])
    have one (i) (hi : i∈a.tail++c.tail) : ((f ∘ t) i).val.1.length<2 := by
      have e : [i]∈drawParts ((a,c)::ps) := by
        rw [drawParts]
        exact List.mem_cons_of_mem _ (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,hi,rfl⟩)))
      have k := sizes _ e i (by simp)
      rw [k]; exact Nat.lt_succ_self 1
    have mark : rMark (f x)=true := by
      cases a with
      | nil => contradiction
      | cons i a =>
        have two : ((f ∘ t) i).val.1.length=2 :=
          sizes [i,c.headD 0] (by simp [drawParts]) i (by simp)
        rw [traceWalk] at p
        change (f (t i)).val.1.length=2 at two
        simp [rMark,p.1,two]
    refine ⟨f z,⟨na,drawTrace_map _ _ f _ _ _ p,mark,?_⟩,
      ⟨nc,drawTrace_map _ _ f _ _ _ q,mark,?_⟩,
      ih (fun i hi => ne _ (by simp [hi])) z r sz⟩
    · exact (drawInterior _ _).mpr (fun _ hi => one _ (List.mem_append.mpr (.inl hi)))
    · exact (drawInterior _ _).mpr (fun _ hi => one _ (List.mem_append.mpr (.inr hi)))
theorem drawChain_tour (t h : Nat → V) (p : V → Bool) (x y : V) (ps : PairsPth) (q : chainPth t h p y x ps) : traceWalk t h x (leftPth ps) y ∧ traceWalk t h x (rightPth ps) y := by
  induction ps generalizing x with
  | nil => exact ⟨q,q⟩
  | cons a ps ih =>
    obtain ⟨z,u,v,e⟩ := q
    obtain ⟨r,s⟩ := ih _ e
    exact ⟨(trace_join _ _ _ _ a.1 (leftPth ps)).mpr ⟨z,u.2.1,r⟩,
      (trace_join _ _ _ _ a.2 (rightPth ps)).mpr ⟨z,v.2.1,s⟩⟩
theorem drawPaired_unique (u : Block) (ps : PairsPth) (du : u.Nodup) (perm : u.Perm (bothPth ps)) (ds es : DShape) (hd : ds∈dShapes u.length u u) (he : es∈dShapes u.length u u) (d : rDraw ds ps) (e : rDraw es ps) (ld : ∀ v : DVert ds, v.val.1.length≤2) (le : ∀ v : DVert es, v.val.1.length≤2) : ds=es := by
  obtain ⟨t,h,ht,hh,x,p⟩ := d
  obtain ⟨r,s,hr,hs,y,q⟩ := e
  have a := drawChain_partition _ _ du perm ds hd _ _ ht _ p ld
  have b := drawChain_partition _ _ du perm es he _ _ hr _ q le
  have ne := nonemptyPth _ _ _ _ _ _ p
  have m := perm.trans (drawParts_perm _ ne)
  have eq (i) (hi : i∈u) (j) (hj : j∈u) : t i=t j ↔ r i=r j := by
    obtain ⟨w,hw,hjw⟩ := List.mem_flatten.mp (m.subset hj)
    exact (a _ hw _ hjw _ hi).trans (b _ hw _ hjw _ hi).symm
  obtain ⟨p1,p2⟩ := drawChain_tour _ _ _ _ _ _ p
  obtain ⟨q1,q2⟩ := drawChain_tour _ _ _ _ _ _ q
  have pv := perm.trans (bothPermPth _)
  have nv : leftPth ps ++ rightPth ps ≠ [] := by
    intro g
    have emp := pv.length_eq
    rw [g,List.length_nil] at emp
    have zp := List.length_eq_zero_iff.mp emp
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ ((dShape_data _ _ _ _ hd).2.2 _ x.property).1
    have := (dShape_support _ _ hd _ x.property).1 hi
    simp [zp] at this
  exact drawSame _ _ du pv nv _ _ hd he _ _ _ _ ht hh hr hs eq _ _
    ((trace_join _ _ _ _ _ _).mpr ⟨x,p1,p2⟩) ((trace_join _ _ _ _ _ _).mpr ⟨y,q1,q2⟩)
theorem drawSize_count (d : Nat → Nat) (l : Blocks) (ok : ∀ w∈l, ∀ i∈w, d i=w.length) (k : Nat) : (l.flatten.map d).count k = k * (l.map List.length).count k := by
  induction l with
  | nil => simp
  | cons w l ih =>
    have e := dSame_count d w w.length (ok w (by simp)) k
    unfold dCount at e
    rw [List.flatten_cons,List.map_append,List.count_append,e,
      ih (fun v hv => ok v (by simp [hv])),List.map_cons,List.count_cons]
    by_cases q : w.length=k
    · simp [q,Nat.mul_add,Nat.add_comm]
    · simp [q]
theorem drawSize_perm (d : Nat → Nat) (l r : Blocks) (p : l.flatten.Perm r.flatten) (kl : ∀ w∈l, w≠[]) (kr : ∀ w∈r, w≠[]) (hl : ∀ w∈l, ∀ i∈w, d i=w.length) (hr : ∀ w∈r, ∀ i∈w, d i=w.length) : (l.map List.length).Perm (r.map List.length) := by
  apply List.perm_iff_count.mpr
  intro k
  by_cases e : k=0
  · have aux (s : Blocks) (h : ∀ w∈s, w≠[]) : (s.map List.length).count 0=0 := by
      apply List.count_eq_zero.mpr
      intro m
      obtain ⟨w,hw,z⟩ := List.mem_map.mp m
      exact h _ hw (List.length_eq_zero_iff.mp z)
    rw [e,aux l kl,aux r kr]
  · have h := (p.map d).count_eq k
    rw [drawSize_count _ _ hl,drawSize_count _ _ hr] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero e) h
theorem drawSizes_weight (u : Block) (ps : PairsPth) (perm : u.Perm (bothPth ps)) (ne : ∀ d∈ps, d.1≠[] ∧ d.2≠[]) (ds : DShape) (hd : ds∈dShapes u.length u u) (t : Nat → DVert ds) (ht : dInc ds Prod.fst t) (sizes : drawSizes (drawParts ps) t) : dProd ds=(-1:Int)^ps.length := by
  obtain ⟨a,_,b⟩ := dShape_data _ _ _ _ hd
  have flat (l : DShape) : (l.map Prod.fst).flatten=l.flatMap Prod.fst := by
    induction l <;> simp_all
  have p : (ds.map Prod.fst).flatten.Perm (drawParts ps).flatten := by
    rw [flat]
    exact a.symm.trans (perm.trans (drawParts_perm _ ne))
  have k : ∀ w∈ds.map Prod.fst, w≠[] := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact (b v hv).1
  have h : ∀ w∈ds.map Prod.fst, ∀ i∈w, (t i).val.1.length=w.length := by
    intro w hw i hi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    rw [ht ⟨v,hv⟩ i hi]
  have eq := drawSize_perm (fun i => (t i).val.1.length) _ _ p k (drawParts_ne _) h sizes
  have pr {l r : List Int} (e : l.Perm r) : l.prod=r.prod := by
    induction e with
    | nil => rfl
    | cons a p ih => simp [ih]
    | swap a b l => simp only [List.prod_cons]; ac_rfl
    | trans p q i j => exact i.trans j
  rw [← drawParts_weight ps]
  simpa only [dProd,List.map_map,Function.comp_def] using pr (eq.map dWeight)
theorem drawPaired_weight (u : Block) (ps : PairsPth) (perm : u.Perm (bothPth ps)) (ds : DShape) (hd : ds∈dShapes u.length u u) (d : rDraw ds ps) (lim : ∀ v : DVert ds, v.val.1.length≤2) : dProd ds=(-1:Int)^ps.length := by
  obtain ⟨t,h,ht,_,x,p⟩ := d
  have sz := (drawChain_sizes u ds hd t h x x ps p lim).1
  exact drawSizes_weight _ _ perm (nonemptyPth _ _ _ _ _ _ p) _ hd t ht sz
theorem drawPaired_words (b : Times) (u : Block) (du : u.Nodup) (mass : wtPth b u=3*n) (a c : Block) (ps : PairsPth) (perm : u.Perm (bothPth ((a,c)::ps))) (ne : ∀ d∈(a,c)::ps, d.1≠[] ∧ d.2≠[]) (red : wtPth b c=wtPth b a+n) (blue : bluePth b ps) : ∃ ds∈dShapes u.length u u, dConn u ds ∧ dOK n b ds ∧ rDraw ds ((a,c)::ps) ∧ dProd ds=(-1:Int)^((a,c)::ps).length := by
  have m : wtPth b (bothPth ((a,c)::ps))=3*n := (time_weight _ _ _ perm.symm).trans mass
  obtain ⟨t,h,x,q,d,_,tr⟩ := rebuildPth _ _ _ _ (perm.nodup du) m ne red blue
  have v := perm.trans (bothPermPth _)
  have nv : leftPth ((a,c)::ps) ++ rightPth ((a,c)::ps) ≠ [] := by
    have na : a≠[] := (ne (a,c) (by simp)).1
    simp [leftPth,na]
  obtain ⟨ds,hd,con,ok,f,ht,hh,inj⟩ := drawConstruct b u du _ v nv t h x tr q
  have parts := perm.trans (drawParts_perm _ ne)
  have map := drawPartition_map _ _ t f parts (drawNamed_partition u _ du perm ne t h x x d) inj
  have sz := drawPartition_size u ds hd du _ parts _ _ ht hh map
  exact ⟨ds,hd,con,ok,⟨_,_,ht,hh,_,drawChain_lift ds _ ne t h _ _ d f sz⟩,
    drawSizes_weight u _ perm ne ds hd _ ht sz⟩
theorem drawPaired (b : Times) (u : Block) (du : u.Nodup) (mass : wtPth b u=3*n) (ps : PairsPth) (code : rCode b n u ps) : ∃ ds∈dShapes u.length u u, dConn u ds ∧ dOK n b ds ∧ rDraw ds ps ∧ dProd ds=(-1:Int)^ps.length := by
  obtain ⟨perm,ne,a,c,l,rfl,red,blue,_⟩ := code
  exact drawPaired_words b u du mass a c l perm ne red blue
end Circle
namespace Circle
abbrev PDatum := PairPth × PairsPth
def pNorm (d : PairPth) : PairPth := (d.1.mergeSort,d.2.mergeSort)
def pLe (d e : PairPth) := decide ([d.1,d.2] ≤ [e.1,e.2])
def pKey (d : PairPth) (ps : PairsPth) : PDatum :=
  (pNorm d,(ps.map pNorm).mergeSort pLe)
theorem pSortEq {α : Type} [LE α] [Std.IsLinearOrder α] [DecidableLE α] (x y : List α) : x.mergeSort = y.mergeSort ↔ x.Perm y := by
  have d (l : List α) : l.mergeSort.Pairwise (· ≤ ·) := by
    have h := List.pairwise_mergeSort (le:= fun a b : α => decide (a≤b))
      (by intro a b c i j; exact decide_eq_true (Std.le_trans (of_decide_eq_true i) (of_decide_eq_true j)))
      (by intro a b; simpa using (Std.le_total (a:=a) (b:=b))) l
    simpa using h
  have p : x.mergeSort.Perm x := List.mergeSort_perm _ _
  have q : y.mergeSort.Perm y := List.mergeSort_perm _ _
  constructor
  · intro h; rw [h] at p; exact p.symm.trans q
  · intro h
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ => Std.le_antisymm) (d x) (d y)
      ((p.trans h).trans q.symm)
theorem pNormEq (d e : PairPth) : pNorm d=pNorm e ↔ d.1.Perm e.1 ∧ d.2.Perm e.2 := by
  simp [pNorm,pSortEq]
theorem pNormSelf (d : PairPth) : pNorm (pNorm d) = pNorm d :=
  (pNormEq _ _).mpr ⟨List.mergeSort_perm _ _,List.mergeSort_perm _ _⟩
theorem pKeyEq (d e : PairPth) (ps qs : PairsPth) : pKey d ps=pKey e qs ↔ pNorm d=pNorm e ∧ (ps.map pNorm).Perm (qs.map pNorm) := by
  have g (l : PairsPth) : (l.mergeSort pLe).Pairwise (fun x y => pLe x y = true) := by
    apply List.pairwise_mergeSort
    · intro a b c h k
      exact decide_eq_true (Std.le_trans (of_decide_eq_true h) (of_decide_eq_true k))
    · intro a b
      simpa [pLe] using (Std.le_total (a:=[a.1,a.2]) (b:=[b.1,b.2]))
  have p := List.mergeSort_perm (ps.map pNorm) pLe
  have q := List.mergeSort_perm (qs.map pNorm) pLe
  rw [pKey,pKey,Prod.mk.injEq]
  apply and_congr_right
  intro _
  constructor
  · intro h; rw [h] at p; exact p.symm.trans q
  · intro h
    apply List.Perm.eq_of_pairwise _ (g _) (g _) ((p.trans h).trans q.symm)
    intro x y _ _ a b
    have z := Std.le_antisymm (of_decide_eq_true a) (of_decide_eq_true b)
    simp at z
    exact Prod.ext z.1 z.2
theorem pKeySelf (d : PairPth) (ps : PairsPth) : pKey (pKey d ps).1 (pKey d ps).2 = pKey d ps := by
  apply (pKeyEq _ _ _ _).mpr
  refine ⟨pNormSelf _,?_⟩
  have t := (List.mergeSort_perm (ps.map pNorm) pLe).map pNorm
  simp only [List.map_map,Function.comp_def,pNormSelf] at t
  exact t
theorem pBothFlat (ps : PairsPth) : bothPth ps = ps.flatMap (fun d => d.1++d.2) := by
  induction ps with
  | nil => rfl
  | cons d ps ih => cases d; simp [bothPth,ih]
theorem pBothPerm (ps qs : PairsPth) (h : ps.Perm qs) : (bothPth ps).Perm (bothPth qs) := by
  rw [pBothFlat,pBothFlat]
  exact h.flatMap_right _
theorem pBothNorm (ps : PairsPth) : (bothPth ps).Perm (bothPth (ps.map pNorm)) := by
  induction ps with
  | nil => exact List.Perm.refl _
  | cons d ps ih =>
    have t := (pNormEq d (pNorm d)).mp (pNormSelf d).symm
    exact t.1.append (t.2.append ih)
theorem pTransfer (b : Times) (n : Nat) (u : Block) (d e : PairPth) (ps qs : PairsPth) (key : pKey d ps=pKey e qs) (h : rCode b n u (d::ps)) : rCode b n u (e::qs) := by
  obtain ⟨r,k⟩ := (pKeyEq _ _ _ _).mp key
  have p : ((d::ps).map pNorm).Perm ((e::qs).map pNorm) := by
    rw [List.map_cons,List.map_cons,r]; exact k.cons _
  have leg (x y : PairPth) (eq : pNorm x=pNorm y) :
      wtPth b x.1=wtPth b y.1 ∧ wtPth b x.2=wtPth b y.2 := by
    obtain ⟨l,m⟩ := (pNormEq _ _).mp eq
    exact ⟨time_weight _ _ _ l,time_weight _ _ _ m⟩
  obtain ⟨perm,ne,a,c,rest,g,red,blue,small⟩ := h
  cases g
  have lift (y : PairPth) (hy : y ∈ qs) : ∃ x∈ps, pNorm x=pNorm y :=
    List.mem_map.mp (k.mem_iff.mpr (List.mem_map.mpr ⟨y,hy,rfl⟩))
  refine ⟨((perm.trans (pBothNorm _)).trans (pBothPerm _ _ p)).trans (pBothNorm _).symm,
    ?_,e.1,e.2,qs,rfl,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,v⟩ := List.mem_map.mp (p.mem_iff.mpr (List.mem_map.mpr ⟨y,hy,rfl⟩))
    obtain ⟨l,m⟩ := (pNormEq _ _).mp v
    exact ⟨fun ey => (ne x hx).1 (List.length_eq_zero_iff.mp (l.length_eq.trans (List.length_eq_zero_iff.mpr ey))),fun ey => (ne x hx).2 (List.length_eq_zero_iff.mp (m.length_eq.trans (List.length_eq_zero_iff.mpr ey)))⟩
  · obtain ⟨l,m⟩ := leg _ _ r
    rw [← l,← m]; exact red
  · intro y hy
    obtain ⟨x,hx,v⟩ := lift y hy
    obtain ⟨l,m⟩ := leg _ _ v
    rw [← l,← m]; exact blue _ hx
  · intro y hy
    obtain ⟨x,hx,v⟩ := lift y hy
    obtain ⟨l,m⟩ := (pNormEq _ _).mp v
    obtain ⟨i,hi,z⟩ := small x hx
    exact ⟨i,l.mem_iff.mp hi,fun j hj => z _ (m.mem_iff.mpr hj)⟩
def pOrders : Nat → PairsPth → List PairsPth
  | 0, _ => [[]]
  | k+1, ps => ps.flatMap fun d => (pOrders k (ps.erase d)).map (d :: ·)
theorem pOrdersMem (k : Nat) (ps qs : PairsPth) (e : ps.length=k) : qs ∈ pOrders k ps ↔ qs.Perm ps := by
  induction k generalizing ps qs with
  | zero => have := List.length_eq_zero_iff.mp e; subst ps; simp [pOrders]
  | succ k ih =>
    rw [pOrders,List.mem_flatMap]
    constructor
    · rintro ⟨d,h,m⟩
      obtain ⟨ys,p,rfl⟩ := List.mem_map.mp m
      have t : (ps.erase d).length=k := by rw [List.length_erase_of_mem h,e]; simp
      exact (((ih _ _ t).mp p).cons d).trans (List.perm_cons_erase h).symm
    · intro p
      cases qs with
      | nil => have := p.length_eq; simp at this; omega
      | cons x qs =>
        have h := p.mem_iff.mp List.mem_cons_self
        have t : (ps.erase x).length=k := by rw [List.length_erase_of_mem h,e]; simp
        exact ⟨x,h,List.mem_map.mpr ⟨qs,(ih _ _ t).mpr
          (p.trans (List.perm_cons_erase h)).cons_inv,rfl⟩⟩
theorem pOrdersFacts (k : Nat) (ps : PairsPth) (e : ps.length=k) (d : ps.Nodup) : (pOrders k ps).Nodup ∧ (pOrders k ps).length=factorial k := by
  induction k generalizing ps with
  | zero => simp [pOrders,factorial]
  | succ k ih =>
    have h (x) (hx : x∈ps) := ih (ps.erase x)
      (by rw [List.length_erase_of_mem hx,e]; simp) (d.erase _)
    rw [pOrders]
    constructor
    · apply flatUniquePth _ _ d
      · intro i hi; exact injMapPth _ _ (by simp) (h i hi).1
      · intro i j z r s
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp r
        obtain ⟨c,_,g⟩ := List.mem_map.mp s
        exact (List.cons.inj g).1.symm
    · rw [flatSizePth _ _ (factorial k),e,factorial]
      intro i hi; rw [List.length_map,(h i hi).2]
def pWords : PairsPth → List PairsPth
  | [] => [[]]
  | d::ps => (ordersPth d.1.length d.1).flatMap fun a =>
      (ordersPth d.2.length d.2).flatMap fun c => (pWords ps).map ((a,c) :: ·)
theorem pWordsMem (ps qs : PairsPth) : qs ∈ pWords ps ↔ qs.map pNorm=ps.map pNorm := by
  induction ps generalizing qs with
  | nil => simp [pWords]
  | cons d ps ih =>
    cases qs with
    | nil => simp [pWords]
    | cons e qs =>
      rcases e with ⟨x,y⟩
      simp [pWords,orderMemPth,ih,pNormEq,and_assoc]
      exact ⟨fun ⟨_,p,_,q,_,r,rfl,rfl,rfl⟩ => ⟨p,q,r⟩,
        fun ⟨p,q,r⟩ => ⟨_,p,_,q,_,r,rfl,rfl,rfl⟩⟩
def pMass (ps : PairsPth) := weightPth (ps.flatMap fun d => [d.1,d.2])
theorem pWordsFacts (ps : PairsPth) (d : (bothPth ps).Nodup) : (pWords ps).Nodup ∧ (pWords ps).length=pMass ps := by
  induction ps with
  | nil => simp [pWords,pMass,weightPth]
  | cons z ps ih =>
    rcases z with ⟨a,c⟩
    rw [bothPth] at d
    obtain ⟨da,t,_⟩ := List.nodup_append.mp d
    obtain ⟨dc,v,_⟩ := List.nodup_append.mp t
    obtain ⟨nd,sz⟩ := ih v
    rw [pWords]
    constructor
    · apply flatUniquePth _ _ (orderUniquePth _ _ da)
      · intro i hi
        apply flatUniquePth _ _ (orderUniquePth _ _ dc)
        · intro j _; exact injMapPth _ _ (by simp) nd
        · intro i j z r s
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp r
          obtain ⟨_,_,g⟩ := List.mem_map.mp s
          exact (Prod.mk.inj (List.cons.inj g).1).2.symm
      · intro i j z r s
        obtain ⟨_,_,r⟩ := List.mem_flatMap.mp r
        obtain ⟨_,_,s⟩ := List.mem_flatMap.mp s
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp r
        obtain ⟨_,_,g⟩ := List.mem_map.mp s
        exact (Prod.mk.inj (List.cons.inj g).1).1.symm
    · rw [flatSizePth _ _ (factorial c.length*pMass ps),orderCountPth _ _ rfl]
      · simp [pMass,weightPth]
      intro i hi
      rw [flatSizePth _ _ (pMass ps),orderCountPth _ _ rfl]
      intro j hj; rw [List.length_map,sz]
theorem pMassPerm (ps qs : PairsPth) (h : ps.Perm qs) : pMass ps=pMass qs := by
  exact ((h.flatMap_right (fun d => [d.1,d.2])).map (fun a => factorial a.length)).prod_nat
def pExpand (d : PairPth) (ps : PairsPth) :=
  (pOrders ps.length ps).flatMap fun qs => pWords (d::qs)
theorem pExpandMem (d e : PairPth) (ps qs : PairsPth) : e::qs ∈ pExpand d ps ↔ pKey e qs=pKey d ps := by
  rw [pKeyEq,pExpand,List.mem_flatMap]
  constructor
  · rintro ⟨l,a,t⟩
    have p := (pOrdersMem _ _ _ rfl).mp a
    rw [pWordsMem,List.map_cons,List.map_cons,List.cons.injEq] at t
    exact ⟨t.1,t.2.symm ▸ p.map pNorm⟩
  · rintro ⟨h,p⟩
    obtain ⟨l,a,t⟩ := perm_liftD pNorm ps _ p.symm
    exact ⟨l,(pOrdersMem _ _ _ rfl).mpr a,(pWordsMem _ _).mpr
      (by rw [List.map_cons,List.map_cons,t,h])⟩
theorem pExpandCons (d : PairPth) (ps xs : PairsPth) (h : xs∈pExpand d ps) : ∃ e qs, xs=e::qs ∧ pKey e qs=pKey d ps := by
  cases xs with
  | nil =>
    obtain ⟨l,_,t⟩ := List.mem_flatMap.mp h
    rw [pWordsMem] at t
    contradiction
  | cons e qs => exact ⟨e,qs,rfl,(pExpandMem _ _ _ _).mp h⟩
theorem pTailNodup (ps : PairsPth) (d : (bothPth ps).Nodup) (ne : ∀ e∈ps, e.1≠[]) : ps.Nodup := by
  induction ps with
  | nil => simp
  | cons e ps ih =>
    change (e.1++(e.2++bothPth ps)).Nodup at d
    obtain ⟨_,t,sep⟩ := List.nodup_append.mp d
    refine List.nodup_cons.mpr ⟨?_,ih (List.nodup_append.mp t).2.1
      (fun x hx => ne x (List.mem_cons_of_mem _ hx))⟩
    intro he
    obtain ⟨a,h⟩ := List.exists_mem_of_ne_nil _ (ne e List.mem_cons_self)
    apply sep _ h a _ rfl
    rw [pBothFlat]
    exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
      ⟨e,he,List.mem_append.mpr (Or.inl h)⟩))
theorem pOrderedFix (ps qs : PairsPth) (fix : ps.map pNorm=ps) (p : qs.Perm ps) : qs.map pNorm=qs := by
  have z : ∀ x∈ps, pNorm x=x := by
    apply List.map_inj_left.mp (show ps.map pNorm=ps.map id by simpa)
  exact (List.map_inj_left.mpr (show ∀ x∈qs, pNorm x=id x from
    fun x h => z _ (p.mem_iff.mp h))).trans (List.map_id _)
theorem pExpandFacts (d : PairPth) (ps : PairsPth) (nd : (bothPth (d::ps)).Nodup) (ne : ∀ e∈ps, e.1≠[]) (fix : ps.map pNorm=ps) : (pExpand d ps).Nodup ∧ (pExpand d ps).length=(codesPth d ps).length := by
  change (d.1++(d.2++bothPth ps)).Nodup at nd
  have dp := pTailNodup ps (List.nodup_append.mp (List.nodup_append.mp nd).2.1).2.1 ne
  obtain ⟨a,b⟩ := pOrdersFacts _ _ rfl dp
  have k (q) (h : q∈pOrders ps.length ps) := (pOrdersMem _ _ _ rfl).mp h
  have w (q) (h : q∈pOrders ps.length ps) :=
    pWordsFacts (d::q) (nd.perm (pBothPerm _ _ ((k _ h).symm.cons d)))
  rw [pExpand]
  constructor
  · apply dNodup_flat _ a
    · intro q h; exact (w q h).1
    intro i hi j hj z x y
    rw [pWordsMem] at x y
    have e := (List.cons.inj (show pNorm d::i.map pNorm=pNorm d::j.map pNorm from
      x.symm.trans y)).2
    rwa [pOrderedFix _ _ fix (k _ hi),pOrderedFix _ _ fix (k _ hj)] at e
  · rw [flatSizePth _ _ (pMass (d::ps)),b,codeCountPth]
    · rfl
    intro q h
    rw [(w q h).2,pMassPerm _ _ ((k _ h).cons d)]
def pReps {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a::l => if a∈l then pReps l else a::pReps l
theorem pRepsMem {α : Type} [DecidableEq α] (l : List α) (a : α) : a∈pReps l ↔ a∈l := by
  induction l with
  | nil => simp [pReps]
  | cons x l ih =>
    rw [pReps]
    split <;> simp [ih] <;> grind
theorem pRepsNd {α : Type} [DecidableEq α] (l : List α) : (pReps l).Nodup := by
  induction l with
  | nil => simp [pReps]
  | cons x l ih => rw [pReps]; split <;> simp_all [pRepsMem]
def pLists {α : Type} (l : List α) : Nat → List (List α)
  | 0 => [[]]
  | k+1 => [] :: l.flatMap (fun i => (pLists l k).map (i::·))
theorem pListsMem {α : Type} (l : List α) (k : Nat) (v : List α) (sz : v.length≤k) (sub : v ⊆ l) : v ∈ pLists l k := by
  induction k generalizing v with
  | zero => have := List.length_eq_zero_iff.mp (show v.length=0 by omega); simp [this,pLists]
  | succ k ih =>
    cases v with
    | nil => simp [pLists]
    | cons x xs =>
      rw [pLists,List.mem_cons]
      exact Or.inr (List.mem_flatMap.mpr ⟨x,sub List.mem_cons_self,
        List.mem_map.mpr ⟨xs,ih _ (by simp at sz; exact sz)
          (fun _ h => sub (List.mem_cons_of_mem _ h)),rfl⟩⟩)
def pCandidates (u : Block) : List PDatum :=
  let v := pLists u u.length
  let p := v.flatMap fun i => v.map (i,·)
  p.flatMap fun d => (pLists p u.length).map (d,·)
theorem pCandidate (b : Times) (n : Nat) (u : Block) (d : PairPth) (ps : PairsPth) (c : rCode b n u (d::ps)) : (d,ps) ∈ pCandidates u := by
  have sz := sizePth (d::ps) c.2.1
  rw [← (bothPermPth _).length_eq,← c.1.length_eq,List.length_cons] at sz
  let v := pLists u u.length
  let p := v.flatMap fun i => v.map (i,·)
  have sub (a) (h : a∈d::ps) : a∈p := by
    obtain ⟨x,y,z⟩ := List.append_of_mem h
    have q := c.1
    rw [pBothFlat,z,List.flatMap_append,List.flatMap_cons] at q
    have len := q.length_eq
    simp only [List.length_append] at len
    have mem (i) (g : i∈a.1 ∨ i∈a.2) : i∈u :=
      q.mem_iff.mpr (List.mem_append.mpr (Or.inr
        (List.mem_append.mpr (Or.inl (List.mem_append.mpr g)))))
    exact List.mem_flatMap.mpr ⟨a.1,pListsMem u _ _ (by omega)
      (fun _ h => mem _ (Or.inl h)),List.mem_map.mpr
        ⟨a.2,pListsMem u _ _ (by omega) (fun _ h => mem _ (Or.inr h)),rfl⟩⟩
  exact List.mem_flatMap.mpr ⟨d,sub d List.mem_cons_self,List.mem_map.mpr
    ⟨ps,pListsMem p _ _ (by omega) (fun _ h => sub _ (List.mem_cons_of_mem _ h)),rfl⟩⟩
def pSplits (b : Times) (n : Nat) (u : Block) :=
  (cuts u).filter fun p => (p.1.map b).sum == n
open scoped Classical in
noncomputable def pHigher (b : Times) (n : Nat) (u : Block) :=
  pReps ((pCandidates u).filter fun p =>
    decide (p.2≠[] ∧ pKey p.1 p.2=p ∧ rCode b n u (p.1::p.2)))
open scoped Classical in
theorem pHigherMem (b : Times) (n : Nat) (u : Block) (p : PDatum) : p∈pHigher b n u ↔ p.2≠[] ∧ pKey p.1 p.2=p ∧ rCode b n u (p.1::p.2) := by
  rw [pHigher,pRepsMem,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨pCandidate _ _ _ _ _ h.2.2,h⟩⟩
def pSingleton (d : PairPth) : PDatum := (d,[])
noncomputable def pBuckets (b : Times) (n : Nat) (u : Block) :=
  (pSplits b n u).map pSingleton ++ pHigher b n u
theorem pBucketMem (b : Times) (n : Nat) (u : Block) (p : PDatum) : p∈pBuckets b n u ↔ (p.2=[] ∧ p.1∈pSplits b n u) ∨ (p.2≠[] ∧ pKey p.1 p.2=p ∧ rCode b n u (p.1::p.2)) := by
  rw [pBuckets,List.mem_append,List.mem_map,pHigherMem]
  apply or_congr _ Iff.rfl
  constructor
  · rintro ⟨a,h,rfl⟩; exact ⟨rfl,h⟩
  · rcases p with ⟨d,w⟩; rintro ⟨e,h⟩
    exact ⟨d,h,Prod.ext rfl e.symm⟩
theorem pBucketNd (b : Times) (n : Nat) (u : Block) (du : u.Nodup) : (pBuckets b n u).Nodup := by
  rw [pBuckets,List.nodup_append]
  exact ⟨injMapPth _ _ (by intro x y z; exact congrArg Prod.fst z)
    ((dCuts_nd u du).filter _),pRepsNd _,by
      rintro x hx y hy rfl
      obtain ⟨d,h,rfl⟩ := List.mem_map.mp hx
      exact ((pHigherMem _ _ _ _).mp hy).1 rfl⟩
theorem pCutUnique (u : Block) (du : u.Nodup) (x y : PairPth) (hx : x∈cuts u) (hy : y∈cuts u) (v : x.1.Perm y.1) : x=y := by
  have a := dCut_eq u x (dFlag y.1) hx
    (fun i h => decide_eq_true (v.mem_iff.mp h))
    (fun i h => decide_eq_false (fun g => dCut_disjoint _ _ hx du i h (v.mem_iff.mpr g)))
  have c := dCut_eq u y (dFlag y.1) hy (fun i h => decide_eq_true h)
    (fun i h => decide_eq_false (dCut_disjoint _ _ hy du i h))
  exact a.trans c.symm
theorem pBucketUnique (b : Times) (n : Nat) (u : Block) (du : u.Nodup) (x y : PDatum) (hx : x∈pBuckets b n u) (hy : y∈pBuckets b n u) (k : pKey x.1 x.2=pKey y.1 y.2) : x=y := by
  obtain ⟨f,p⟩ := (pKeyEq _ _ _ _).mp k
  have l := p.length_eq
  rw [List.length_map,List.length_map] at l
  rw [pBucketMem] at hx hy
  rcases hx with ⟨ex,a⟩|⟨nx,ax,_⟩ <;> rcases hy with ⟨ey,c⟩|⟨ny,ay,_⟩
  · exact Prod.ext (pCutUnique _ du _ _ (List.mem_filter.mp a).1 (List.mem_filter.mp c).1
      ((pNormEq _ _).mp f).1) (ex.trans ey.symm)
  · exact False.elim (ny (List.length_eq_zero_iff.mp (by rw [← l,ex]; rfl)))
  · exact False.elim (nx (List.length_eq_zero_iff.mp (by rw [l,ey]; rfl)))
  · exact ax.symm.trans (k.trans ay)
theorem pSplitWeights (b : Times) (n : Nat) (u : Block) (mass : wtPth b u=3*n) (d : PairPth) (h : d∈pSplits b n u) : u.Perm (d.1++d.2) ∧ wtPth b d.1=n ∧ wtPth b d.2=2*n := by
  obtain ⟨m,z⟩ := List.mem_filter.mp h
  have e : wtPth b d.1=n := beq_iff_eq.mp z
  have p := dCut_perm u _ m
  have w : wtPth b u=wtPth b d.1+wtPth b d.2 := dMass_cut b u _ _ p
  exact ⟨p,e,by omega⟩
theorem pBucketCode (b : Times) (n : Nat) (hn : 0<n) (u : Block) (mass : wtPth b u=3*n) (p : PDatum) (h : p∈pBuckets b n u) : rCode b n u (p.1::p.2) ∧ p.2.map pNorm=p.2 := by
  rcases (pBucketMem _ _ _ _).mp h with ⟨nil,sp⟩|⟨_,fix,c⟩
  · obtain ⟨l,r,s⟩ := pSplitWeights b n u mass _ sp
    have ne (x : Block) (e : 0<wtPth b x) : x≠[] := by intro t; rw [t] at e; contradiction
    rw [nil]
    refine ⟨⟨?_,?_,p.1.1,p.1.2,[],rfl,by omega,by simp [bluePth],by simp⟩,rfl⟩
    · change u.Perm (p.1.1++(p.1.2++[]))
      rw [List.append_nil]; exact l
    · intro d hd; rw [List.mem_singleton.mp hd]
      exact ⟨ne _ (by omega),ne _ (by omega)⟩
  · refine ⟨c,?_⟩
    have q := congrArg Prod.snd fix
    change (p.2.map pNorm).mergeSort pLe=p.2 at q
    have t := List.mergeSort_perm (p.2.map pNorm) pLe
    rw [q] at t
    exact pOrderedFix _ _ (by simp only [List.map_map,Function.comp_def,pNormSelf]) t
theorem pBucketCover (b : Times) (n : Nat) (u : Block) (du : u.Nodup) (mass : wtPth b u=3*n) (ps : PairsPth) (c : rCode b n u ps) : ∃ p∈pBuckets b n u, ps∈pExpand p.1 p.2 := by
  obtain ⟨a,t,q,e,w,h,s⟩ := c.2.2
  subst ps
  cases q with
  | nil =>
    have l := c.1
    simp only [bothPth,List.append_nil] at l
    have g : wtPth b u=wtPth b a+wtPth b t := dMass_cut b _ _ _ l
    have v : wtPth b a=n := by omega
    let p := (insidePth u a,outsidePth u a)
    have m : p∈cuts u := dCut_filter u _
    have r : p.1.Perm a := by
      apply extPth _ _ (du.sublist List.filter_sublist) (List.nodup_append.mp (du.perm l)).1
      intro i
      change i∈insidePth u a ↔ i∈a
      simp only [insidePth,List.mem_filter,decide_eq_true_eq]
      exact ⟨And.right,fun h => ⟨l.mem_iff.mpr (List.mem_append.mpr (Or.inl h)),h⟩⟩
    have z : p.2.Perm t := by
      have f := (dCut_perm _ _ m).symm.trans l
      have aux (a x y : Block) (p : (a++x).Perm (a++y)) : x.Perm y := by
        induction a with
        | nil => exact p
        | cons i a ih => exact ih p.cons_inv
      exact aux a _ _ ((r.symm.append_right p.2).trans f)
    have sp : p∈pSplits b n u :=
      List.mem_filter.mpr ⟨m,beq_iff_eq.mpr ((time_weight _ _ _ r).trans v)⟩
    exact ⟨(p,[]),(pBucketMem _ _ _ _).mpr (Or.inl ⟨rfl,sp⟩),
      (pExpandMem _ _ _ _).mpr ((pKeyEq _ _ _ _).mpr
        ⟨(pNormEq _ _).mpr ⟨r.symm,z.symm⟩,List.Perm.refl _⟩)⟩
  | cons x xs =>
    let p := pKey (a,t) (x::xs)
    have id : pKey p.1 p.2=p := pKeySelf _ _
    have eq := (pKeyEq _ _ _ _).mp id
    have ne : p.2≠[] := by
      intro k
      have l := eq.2.length_eq
      rw [k] at l
      simp at l
    exact ⟨p,(pBucketMem _ _ _ _).mpr (Or.inr ⟨ne,id,pTransfer _ _ _ _ _ _ _ id.symm c⟩),
      (pExpandMem _ _ _ _).mpr id.symm⟩
noncomputable def pCodes (b : Times) (n : Nat) (u : Block) :=
  (pBuckets b n u).flatMap fun p => pExpand p.1 p.2
theorem pCodesMem (b : Times) (n : Nat) (hn : 0<n) (u : Block) (du : u.Nodup) (mass : wtPth b u=3*n) (ps : PairsPth) : ps∈pCodes b n u ↔ rCode b n u ps := by
  rw [pCodes,List.mem_flatMap]
  refine ⟨?_,pBucketCover b n u du mass ps⟩
  rintro ⟨p,h,g⟩
  obtain ⟨e,q,rfl,k⟩ := pExpandCons _ _ _ g
  exact pTransfer _ _ _ _ _ _ _ k.symm (pBucketCode b n hn u mass p h).1
theorem pBucketFacts (b : Times) (n : Nat) (hn : 0<n) (u : Block) (du : u.Nodup) (mass : wtPth b u=3*n) (p : PDatum) (h : p∈pBuckets b n u) : (pExpand p.1 p.2).Nodup ∧ (pExpand p.1 p.2).length=(codesPth p.1 p.2).length := by
  obtain ⟨c,f⟩ := pBucketCode b n hn u mass p h
  exact pExpandFacts _ _ (du.perm c.1) (fun x g => (c.2.1 x (List.mem_cons_of_mem _ g)).1) f
theorem pCodesNd (b : Times) (n : Nat) (hn : 0<n) (u : Block) (du : u.Nodup) (mass : wtPth b u=3*n) : (pCodes b n u).Nodup := by
  apply dNodup_flat _ (pBucketNd b n u du)
  · intro p h; exact (pBucketFacts _ _ hn _ du mass p h).1
  intro x hx y hy z a c
  obtain ⟨r,ps,rfl,w⟩ := pExpandCons _ _ _ a
  exact pBucketUnique _ _ _ du x y hx hy (w.symm.trans ((pExpandMem _ _ _ _).mp c))
theorem pConst {α : Type} (l : List α) (c : Int) : tot l (fun _ => c) = c*l.length := by
  induction l with
  | nil => simp
  | cons a l ih => rw [tc,ih,List.length_cons,Int.natCast_add,Int.natCast_one,
      Int.mul_add,Int.mul_one,Int.add_comm]
theorem pSigns (b : Times) (n : Nat) (hn : 0<n) (u : Block) (du : u.Nodup) (mass : wtPth b u=3*n) : tot (pCodes b n u) (fun ps => (-1:Int)^ps.length) = tot (pSplits b n u) (fun a => signedWordsPth a []) + tot (pHigher b n u) (fun d => signedWordsPth d.1 d.2) := by
  rw [pCodes,dTot_flat]
  have e (p : PDatum) (h : p∈pBuckets b n u) :
      tot (pExpand p.1 p.2) (fun ps => (-1:Int)^ps.length) = signedWordsPth p.1 p.2 := by
    have q (ps : PairsPth) (w : ps∈pExpand p.1 p.2) :
        (-1:Int)^ps.length = (-1:Int)^(p.2.length+1) := by
      obtain ⟨r,ys,rfl,k⟩ := pExpandCons _ _ _ w
      have l := ((pKeyEq _ _ _ _).mp k).2.length_eq
      rw [List.length_map,List.length_map] at l
      rw [List.length_cons,l]
    rw [dTot_congr _ _ _ q,pConst,signedWordsPth,pConst,
      (pBucketFacts _ _ hn _ du mass p h).2]
  rw [dTot_congr _ _ _ e]
  simp only [pBuckets,tot,List.map_append,List.sum_append,List.map_map,Function.comp_def,pSingleton]
theorem pOrderBounds (b : Times) (n : Nat) (u : Block) (du : u.Nodup) (mass : wtPth b u=3*n) (p : PDatum) (hp : p∈pHigher b n u) : 2 ≤ p.2.length+1 ∧ 2*(p.2.length+1)≤u.length ∧ 2^p.2.length≤(pSplits b n u).length := by
  obtain ⟨ne,_,q,legs,sorted⟩ := (pHigherMem _ _ _ _).mp hp
  have red : redPth b n (p.1::p.2) := by
    obtain ⟨a,c,l,e,h,g,_⟩ := sorted
    rw [e]
    exact ⟨[],(a,c),l,rfl,g,h⟩
  have len := sizePth _ legs
  have perm := q.trans (bothPermPth _)
  rw [← perm.length_eq,List.length_cons] at len
  have pos := List.length_pos_iff.mpr ne
  refine ⟨by omega,len,?_⟩
  have k := powerPth b u _ du mass perm red (fun d h => (legs d h).1)
    ((pSplits b n u).map Prod.fst)
  rw [List.length_cons,Nat.add_sub_cancel,List.length_map] at k
  apply k
  intro a da sub wa
  let d := (insidePth u a,outsidePth u a)
  have v : a.Perm d.1 := by
    apply extPth _ _ da (du.sublist List.filter_sublist)
    intro x
    change x∈a ↔ x∈insidePth u a
    simp only [insidePth,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => ⟨sub h,h⟩,And.right⟩
  have z : d ∈ pSplits b n u := List.mem_filter.mpr ⟨dCut_filter u _,
    beq_iff_eq.mpr ((time_weight _ _ _ v.symm).trans wa)⟩
  exact ⟨_,List.mem_map.mpr ⟨_,z,rfl⟩,v⟩
open scoped Classical in
theorem pDouble {α β : Type} (rows : List α) (cols : List β) (f : α → Int) (g : β → Int)
    (ok : α → Prop) [∀ x, Decidable (ok x)] (R : α → β → Prop) (dr : rows.Nodup) (dc : cols.Nodup)
    (ex : ∀ x∈rows, ok x → ∃ y∈cols, R x y)
    (inj : ∀ x∈rows, ok x → ∀ y∈cols, ∀ z∈cols, R x y → R x z → y=z)
    (rev : ∀ y∈cols, ∃ x∈rows, ok x ∧ R x y ∧ f x=g y)
    (uniq : ∀ y∈cols, ∀ x∈rows, ∀ z∈rows, ok x → ok z → R x y → R z y → x=z) :
    tot rows (fun x => if ok x then f x else 0) = tot cols g := by
  let M := fun x y => if ok x ∧ R x y then f x else 0
  have a (x) (hx : x∈rows) : (if ok x then f x else 0) = tot cols (M x) := by
    by_cases e : ok x
    · obtain ⟨y,hy,w⟩ := ex x hx e
      rw [ite_eq_left e]
      exact (dTot_one cols dc (R x) y hy w
        (fun z hz t => inj x hx e z hz y hy t w) _ _ (by intro z _ t; simp [M,e,t])
        (by intro z _ t; simp [M,t])).symm
    · simp only [ite_eq_right e]
      exact (dTot_zero _ _ (fun z _ => by simp [M,e])).symm
  have c (y) (hy : y∈cols) : tot rows (fun x => M x y) = g y := by
    obtain ⟨z,hz,e,w,v⟩ := rev y hy
    have u (x) (hx : x∈rows) (i : ok x ∧ R x y) : x=z :=
      uniq y hy x hx z hz i.1 e i.2 w
    apply dTot_one rows dr (fun x => ok x ∧ R x y) z hz ⟨e,w⟩ u
    · intro x hx p
      rw [u x hx p]
      simp [M,e,w,v]
    · intro x _ p; simp [M,p]
  rw [dTot_congr _ _ _ a,dTot_swap rows cols M]
  exact dTot_congr _ _ _ c
variable {n : Nat} [NeZero n]
theorem pSimpleSum (b : Times) (a : Nat) (u : Block) (du : (a::u).Nodup) (zero : n∣((a::u).map b).sum) (simple : ∀ ds∈dShapes (a::u).length (a::u) (a::u), dConn (a::u) ds → dOK n b ds → ∃ w, w.Perm u ∧ rSimple ds (a::w)) : dH n b (a::u) = dC (a::u) := by
  classical
  let l := a::u
  let w := ordersPth u.length u
  have mem (v) : v∈w ↔ v.Perm u := orderMemPth _ _ _ rfl
  have h : tot w (fun _ => (1:Int)) = dC (a::u) := by
    rw [pConst,Int.one_mul,orderCountPth _ _ rfl]; rfl
  rw [← h,dH]
  apply pDouble (dShapes l.length l l) w dProd (fun _ => 1) (fun ds => dConn l ds ∧ dOK n b ds)
    (fun ds v => rSimple ds (a::v)) (dShapes_nd _ _ _ du du)
    (orderUniquePth _ _ (List.nodup_cons.mp du).2)
  · intro ds hd q
    obtain ⟨v,p,g⟩ := simple ds hd q.1 q.2
    exact ⟨v,(mem v).mpr p,g⟩
  · intro ds hd _ v hv z hz g k
    exact rSimpleUnique _ _ _ hd _ _ ((mem _).mp hv) ((mem _).mp hz) g k
  · intro v hv
    obtain ⟨ds,hd,c,m,g,e⟩ := drawSimple b _ _ du (((mem _).mp hv).symm.cons a) (by simp) zero
    exact ⟨ds,hd,⟨c,m⟩,g,e⟩
  · intro v hv ds hd es he _ _ g k
    exact drawSimple_unique _ _ du (((mem _).mp hv).symm.cons a) ds es hd he g k
theorem pComplement (b : Times) (u : Block) (du : u.Nodup) (pos : ∀ i, 0<b i) (mass : wtPth b u=3*n) (no : noTriplePth b n u) (d : PairPth) (h : d∈pSplits b n u) : dH n b d.2 = dC d.2 := by
  obtain ⟨perm,r,s⟩ := pSplitWeights _ _ _ mass d h
  rcases d with ⟨v,l⟩
  change wtPth b l=2*n at s
  cases l with
  | nil =>
    have hn := Nat.pos_of_ne_zero (NeZero.ne n)
    simp [wtPth] at s
    omega
  | cons a l =>
    have nd := (List.nodup_append.mp (du.perm perm)).2.1
    have zero : n∣wtPth b (a::l) := by rw [s]; exact Nat.dvd_mul_left _ _
    refine pSimpleSum b a l nd zero ?_
    intro ds hd c ok
    exact rExtractComplement b a l u v ds hd nd pos mass no perm r c ok
theorem pLinear (b : Times) (u : Block) (du : u.Nodup) (pos : ∀ i, 0<b i) (mass : wtPth b u=3*n) (no : noTriplePth b n u) : (n:Int)*dLinear n b u=tot (pSplits b n u) (splitTermPth n) := by
  rw [dLinear_family b u mass,← dTot_mul]
  apply dTot_congr
  intro d hd
  rw [pComplement b u du pos mass no d hd,← Int.mul_assoc]
  rfl
omit [NeZero n] in
theorem pNoQuad (b : Times) (u : Block) (no : noTriplePth b n u) : dTriples n b u=[] ∧ dQuad n b u=0 := by
  have e : dTriples n b u=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨p,hp,g⟩ := List.mem_flatMap.mp hx
    split at g
    · rename_i a
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp g
      obtain ⟨m,w⟩ := List.mem_filter.mp hq
      obtain ⟨v,z⟩ := Bool.and_eq_true _ _ |>.mp w
      have t := (dFirst_perm _ _ hp).trans ((dFirst_perm _ _ m).append_left p.1)
      rw [← List.append_assoc] at t
      exact no _ _ _ t a (beq_iff_eq.mp v) (beq_iff_eq.mp z)
    · contradiction
  exact ⟨e,by rw [dQuad,e,tn]⟩
abbrev PIndex := Sum Block PairsPth
def pSign : PIndex → Int
  | .inl _ => 1
  | .inr ps => (-1:Int)^ps.length
def pMatch (a : Nat) (ds : DShape) : PIndex → Prop
  | .inl w => rSimple ds (a::w)
  | .inr ps => rDraw ds ps
noncomputable def pIndices (b : Times) (n a : Nat) (u : Block) : List PIndex :=
  (ordersPth u.length u).map Sum.inl ++ (pCodes b n (a::u)).map Sum.inr
omit [NeZero n] in
theorem pIndexSimple (b : Times) (n a : Nat) (u w : Block) : Sum.inl w∈pIndices b n a u ↔ w.Perm u := by
  simp [pIndices,orderMemPth]
omit [NeZero n] in
theorem pIndexPair (b : Times) (n a : Nat) (hn : 0<n) (u : Block) (du : (a::u).Nodup) (mass : wtPth b (a::u)=3*n) (ps : PairsPth) : Sum.inr ps∈pIndices b n a u ↔ rCode b n (a::u) ps := by
  simp [pIndices,pCodesMem b n hn _ du mass]
omit [NeZero n] in
theorem pIndexNd (b : Times) (n a : Nat) (hn : 0<n) (u : Block) (du : (a::u).Nodup) (mass : wtPth b (a::u)=3*n) : (pIndices b n a u).Nodup := by
  rw [pIndices,List.nodup_append]
  exact ⟨injMapPth _ _ (by simp) (orderUniquePth _ _ (List.nodup_cons.mp du).2),
    injMapPth _ _ (by simp) (pCodesNd _ _ hn _ du mass),by
      intro x hx y hy e
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      contradiction⟩
omit [NeZero n] in
theorem pIndexValue (b : Times) (n a : Nat) (hn : 0<n) (u : Block) (du : (a::u).Nodup) (mass : wtPth b (a::u)=3*n) : tot (pIndices b n a u) pSign = dC (a::u) + (tot (pSplits b n (a::u)) (fun d => signedWordsPth d []) + tot (pHigher b n (a::u)) (fun d => signedWordsPth d.1 d.2)) := by
  rw [← pSigns _ _ hn _ du mass,pIndices]
  have g : tot (ordersPth u.length u) (fun _ => (1:Int))=dC (a::u) := by
    rw [pConst,Int.one_mul,orderCountPth _ _ rfl]; rfl
  rw [← g]
  simp only [tot,List.map_append,List.sum_append,List.map_map,Function.comp_def,pSign]
theorem pMatchUnique (b : Times) (a : Nat) (u : Block) (ds : DShape) (hd : ds∈dShapes (a::u).length (a::u) (a::u)) (du : (a::u).Nodup) (pos : ∀ i, 0<b i) (mass : wtPth b (a::u)=3*n) (no : noTriplePth b n (a::u)) (conn : dConn (a::u) ds) (ok : dOK n b ds) (i j : PIndex) (hi : i∈pIndices b n a u) (hj : j∈pIndices b n a u) (mi : pMatch a ds i) (mj : pMatch a ds j) : i=j := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  cases i <;> cases j
  · exact congrArg Sum.inl (rSimpleUnique _ _ _ hd _ _
      ((pIndexSimple _ _ _ _ _).mp hi) ((pIndexSimple _ _ _ _ _).mp hj) mi mj)
  · exact False.elim (rExclusion b n _ _ hd du _
      (((pIndexSimple _ _ _ _ _).mp hi).symm.cons a) mi _
      ((pIndexPair _ _ _ hn _ du mass _).mp hj) mj)
  · exact False.elim (rExclusion b n _ _ hd du _
      (((pIndexSimple _ _ _ _ _).mp hj).symm.cons a) mj _
      ((pIndexPair _ _ _ hn _ du mass _).mp hi) mi)
  · exact congrArg Sum.inr (rCodeUnique b _ _ hd du
      (rDegree b _ _ hd du pos mass no conn ok) _ _
      ((pIndexPair _ _ _ hn _ du mass _).mp hi)
      ((pIndexPair _ _ _ hn _ du mass _).mp hj) mi mj)
theorem pDiagramSum (b : Times) (a : Nat) (u : Block) (du : (a::u).Nodup) (pos : ∀ i, 0<b i) (mass : wtPth b (a::u)=3*n) (no : noTriplePth b n (a::u)) : dH n b (a::u) = tot (pIndices b n a u) pSign := by
  classical
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  let l := a::u
  rw [dH]
  apply pDouble _ _ dProd pSign (fun ds => dConn l ds ∧ dOK n b ds)
    (pMatch a) (dShapes_nd _ _ _ du du) (pIndexNd b n _ hn _ du mass)
  · intro ds hd q
    rcases rExtract b a u ds hd du pos mass no q.1 q.2 with ⟨v,p,g⟩|⟨ps,c,t⟩
    · exact ⟨.inl v,(pIndexSimple _ _ _ _ _).mpr p,g⟩
    · exact ⟨.inr ps,(pIndexPair _ _ _ hn _ du mass _).mpr c,t⟩
  · intro ds hd q i hi j hj
    exact pMatchUnique b a u ds hd du pos mass no q.1 q.2 i j hi hj
  · intro i hi
    cases i with
    | inl w =>
      have z : n ∣ ((a::u).map b).sum := by
        change n ∣ wtPth b (a::u)
        rw [mass]; exact Nat.dvd_mul_left _ _
      have p := ((pIndexSimple _ _ _ _ _).mp hi).symm.cons a
      obtain ⟨ds,hd,c,ok,g,v⟩ := drawSimple b _ _ du p (by simp) z
      exact ⟨ds,hd,⟨c,ok⟩,g,v⟩
    | inr ps =>
      have p := (pIndexPair _ _ _ hn _ du mass _).mp hi
      obtain ⟨ds,hd,c,ok,g,v⟩ := drawPaired b _ du mass ps p
      exact ⟨ds,hd,⟨c,ok⟩,g,v⟩
  · intro i hi ds hd es he x y g k
    cases i with
    | inl w =>
      exact drawSimple_unique _ _ du (((pIndexSimple _ _ _ _ _).mp hi).symm.cons a)
        ds es hd he g k
    | inr ps =>
      exact drawPaired_unique _ ps du ((pIndexPair _ _ _ hn _ du mass _).mp hi).1
        ds es hd he g k (rDegree b l ds hd du pos mass no x.1 x.2)
          (rDegree b l es he du pos mass no y.1 y.2)
theorem pH (b : Times) (u : Block) (du : u.Nodup) (pos : ∀ i, 0<b i) (mass : wtPth b u=3*n) (no : noTriplePth b n u) : dH n b u = dC u + (tot (pSplits b n u) (fun d => signedWordsPth d []) + tot (pHigher b n u) (fun d => signedWordsPth d.1 d.2)) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  cases u with
  | nil => simp [wtPth] at mass; omega
  | cons a u => exact (pDiagramSum b a u du pos mass no).trans (pIndexValue b n a hn u du mass)
theorem pPaired (b : Times) (u : Block) (du : u.Nodup) (pos : ∀ i, 0<b i) (as : List Nat) (a : Nat) (mass : a+as.sum=2*n+1) (labels : u.map b = (a::as) ++ [n-1]) (no : noTriplePth b n u) : placements as (arc (0 : Fin n) a) = basicPth n u (pSplits b n u) + tot (pHigher b n u) (fun d => (-1:Int)^(d.2.length+1) * factorial d.2.length * weightPth (blocksPth d.1 d.2)) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have m : wtPth b u=3*n := by
    rw [wtPth,labels,List.sum_append,List.sum_cons,List.sum_singleton]
    omega
  rw [dQuadratic_formula b u du pos as a mass labels,pH b u du pos m no,
    pLinear b u du pos m no,(pNoQuad b u no).2,Int.mul_zero,Int.add_zero,
    ← sumCodesPth n u (pSplits b n u) (pHigher b n u)]
  exact (show ∀ a b c d : Int, a+(b+c)+d=a+d+b+c by intros; omega) _ _ _ _
theorem pFirstCut (i : Nat) (u a c : Block) (du : (i::u).Nodup) (p : (i::u).Perm (a++c)) (hi : i∈a) : ∃ d∈dFirst (i::u), d.1.Perm a ∧ d.2.Perm c := by
  let f := dFlag a
  let d := ((i::u).filter f,(i::u).filter (fun x => !f x))
  have k : d∈dFirst (i::u) := by
    have e : f i=true := decide_eq_true hi
    rw [dFirst]
    exact List.mem_map.mpr ⟨_,dCut_filter u f,by simp [d,e]⟩
  have l : d.1.Perm a := by
    apply extPth _ _ (du.sublist List.filter_sublist) (List.nodup_append.mp (du.perm p)).1
    intro x
    simp only [List.mem_filter,f,dFlag,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨p.mem_iff.mpr (List.mem_append.mpr (Or.inl h)),h⟩⟩
  have g := (l.symm.append_right d.2).trans ((dFirst_perm _ _ k).symm.trans p)
  have cancelL (a x y : Block) (p : (a++x).Perm (a++y)) : x.Perm y := by
    induction a with
    | nil => exact p
    | cons i a ih => exact ih p.cons_inv
  exact ⟨d,k,l,cancelL _ _ _ g⟩
theorem pTwoCut (b : Times) (u a c : Block) (du : u.Nodup) (p : u.Perm (a++c)) (wa : wtPth b a=n) (wc : wtPth b c=n) : ∃ q, q∈dPairs n b u := by
  cases u with
  | nil =>
    have z := p.nil_eq
    have e := (List.append_eq_nil_iff.mp z.symm).1
    rw [e] at wa
    exact False.elim (NeZero.ne n wa.symm)
  | cons i u =>
    have go (x y : Block) (p : (i::u).Perm (x++y)) (h : i∈x)
        (vx : wtPth b x=n) (vy : wtPth b y=n) : ∃ q, q∈dPairs n b (i::u) := by
      obtain ⟨d,k,l,r⟩ := pFirstCut _ _ _ _ du p h
      exact ⟨d,List.mem_filter.mpr ⟨k,Bool.and_eq_true _ _ |>.mpr
        ⟨beq_iff_eq.mpr ((time_weight _ _ _ l).trans vx),
         beq_iff_eq.mpr ((time_weight _ _ _ r).trans vy)⟩⟩⟩
    rcases List.mem_append.mp (p.mem_iff.mp List.mem_cons_self) with h|h
    · exact go _ _ p h wa wc
    · exact go _ _ (p.trans List.perm_append_comm) h wc wa
theorem pNoTriplesIff (b : Times) (u : Block) (du : u.Nodup) : dTriples n b u=[] ↔ noTriplePth b n u := by
  refine ⟨?_,fun h => (pNoQuad _ _ h).1⟩
  intro empty a c d perm wa wc wd
  cases u with
  | nil =>
    have e := perm.nil_eq
    simp at e
    rw [e.1] at wa
    exact NeZero.ne n wa.symm
  | cons i u =>
    have go (x y z : Block) (p : (i::u).Perm (x++(y++z))) (h : i∈x)
        (wx : wtPth b x=n) (wy : wtPth b y=n) (wz : wtPth b z=n) : False := by
      obtain ⟨r,k,l,t⟩ := pFirstCut _ _ _ _ du p h
      have nd := (List.nodup_append.mp (du.perm (dFirst_perm _ _ k))).2.1
      obtain ⟨q,hq⟩ := pTwoCut b _ _ _ nd t wy wz
      have e : (r.1.map b).sum=n := (time_weight _ _ _ l).trans wx
      have m : (r.1,q) ∈ dTriples n b (i::u) := List.mem_flatMap.mpr
        ⟨r,k,by rw [ite_eq_left e]; exact List.mem_map.mpr ⟨_,hq,rfl⟩⟩
      rw [empty] at m
      contradiction
    have h := perm.mem_iff.mp List.mem_cons_self
    simp only [List.mem_append] at h
    rw [List.append_assoc] at perm
    rcases h with (e|e)|e
    · exact go _ _ _ perm e wa wc wd
    · exact go _ _ _ (perm.trans (List.perm_append_comm_assoc a c d)) e wc wa wd
    · rw [← List.append_assoc] at perm
      exact go _ _ _ (perm.trans List.perm_append_comm) e wd wa wc
noncomputable def pLayer (b : Times) (n : Nat) (u : Block) (k : Nat) :=
  (pHigher b n u).filter (fun d => d.2.length+1 == k)
def pRange (m : Nat) := (List.range (m+1)).filter (fun k => decide (2≤k))
noncomputable def pOrderSum (b : Times) (n : Nat) (u : Block) :=
  tot (pRange u.length) fun k =>
    (-1:Int)^k * factorial (k-1) * tot (pLayer b n u k) (fun d => weightPth (blocksPth d.1 d.2))
omit [NeZero n] in
theorem pLayerBounds (b : Times) (n : Nat) (u : Block) (du : u.Nodup) (mass : wtPth b u=3*n) (k : Nat) (p : pLayer b n u k≠[]) : 2≤k ∧ 2*k≤u.length ∧ 2^(k-1)≤(pSplits b n u).length := by
  obtain ⟨d,h⟩ := List.exists_mem_of_ne_nil _ p
  obtain ⟨hd,e⟩ := List.mem_filter.mp h
  rw [← beq_iff_eq.mp e,Nat.add_sub_cancel]
  exact pOrderBounds _ _ _ du mass _ hd
omit [NeZero n] in
theorem pOrderGrouped (b : Times) (n : Nat) (u : Block) (du : u.Nodup) (mass : wtPth b u=3*n) : pOrderSum b n u = tot (pHigher b n u) (fun d => (-1:Int)^(d.2.length+1)*factorial d.2.length*weightPth (blocksPth d.1 d.2)) := by
  let w := fun d : PDatum => (weightPth (blocksPth d.1 d.2) : Int)
  let g := fun k d => if (d : PDatum).2.length+1 == k then
    (-1:Int)^k * factorial (k-1)*w d else 0
  have a (k : Nat) :
      (-1:Int)^k * factorial (k-1) * tot (pLayer b n u k) w = tot (pHigher b n u) (g k) := by
    rw [← dTot_mul,pLayer,dTot_filter]
  unfold pOrderSum
  rw [dTot_congr _ _ _ (fun k _ => a k),dTot_swap _ _ g]
  apply dTot_congr
  intro d hd
  obtain ⟨lo,hi,_⟩ := pOrderBounds b n _ du mass _ hd
  have m : d.2.length+1∈pRange u.length :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true lo⟩
  apply dTot_one _ (List.nodup_range.filter _) (fun k => k=d.2.length+1)
    _ m rfl (fun _ _ e => e)
  · intro k _ e; subst k; simp [g,w]
  · intro k _ e; simp [g,Ne.symm e]
theorem pPairedInput (a : Nat) (as : Block) (hn : 1<n)
    (lengths : ∀ i∈a::as, 0<i ∧ i<n) (mass : a+as.sum=2*n+1) :
    let l := (a::as)++[n-1]
    let b := dLengths l
    let u := List.range l.length
    dTriples n b u=[] →
      placements as (arc (0 : Fin n) a) =
        basicPth n u (pSplits b n u) + pOrderSum b n u := by
  intro l b u empty
  have pos : ∀ i, 0<b i := by
    apply dLengths_pos
    intro i hi
    rcases List.mem_append.mp hi with h|h
    · exact (lengths i h).1
    · simp only [List.mem_singleton] at h; omega
  have z : wtPth b u=3*n := by
    change ((List.range l.length).map (dLengths l)).sum=3*n
    rw [dLengths_map]
    simp only [l,List.sum_append,List.sum_cons,List.sum_nil]
    omega
  have du : u.Nodup := List.nodup_range
  rw [pOrderGrouped b n u du z]
  exact pPaired b u du pos as a mass (dLengths_map l) ((pNoTriplesIff _ _ du).mp empty)
def pPartition (b : Times) (n : Nat) (u : Block) (d : PairPth) (ps : PairsPth) :=
  u.Perm (bothPth (d::ps)) ∧ (∀ e∈d::ps, e.1≠[] ∧ e.2≠[]) ∧
    wtPth b d.2=wtPth b d.1+n ∧ bluePth b ps
open scoped Classical in
noncomputable def pOrient (d : PairPth) : PairPth :=
  if rSmall d.1 d.2 then d else (d.2,d.1)
noncomputable def pUnordered (d : PairPth) := pNorm (pOrient d)
theorem pSmallCongr (x y : PairPth) (a : x.1.Perm y.1) (c : x.2.Perm y.2) : rSmall x.1 x.2 ↔ rSmall y.1 y.2 := by
  constructor
  · rintro ⟨i,m,g⟩; exact ⟨i,a.mem_iff.mp m,fun j h => g j (c.mem_iff.mpr h)⟩
  · rintro ⟨i,m,g⟩; exact ⟨i,a.mem_iff.mpr m,fun j h => g j (c.mem_iff.mp h)⟩
theorem pOrientEq (x y : PairPth) (a : x.1.Perm y.1) (c : x.2.Perm y.2) : pUnordered x = pUnordered y := by
  by_cases h : rSmall y.1 y.2
  · simp only [pUnordered,pOrient,h,(pSmallCongr _ _ a c).mpr h,ite_true]
    exact (pNormEq _ _).mpr ⟨a,c⟩
  · have g : ¬rSmall x.1 x.2 := fun t => h ((pSmallCongr _ _ a c).mp t)
    simp only [pUnordered,pOrient,h,g,ite_false]
    exact (pNormEq _ _).mpr ⟨c,a⟩
theorem pOrientSwap (x : PairPth) (d : (x.1++x.2).Nodup) (i : x.1≠[]) (j : x.2≠[]) : pUnordered x = pUnordered (x.2,x.1) := by
  have t : ¬ (rSmall x.1 x.2 ∧ rSmall x.2 x.1) := by
    rintro ⟨⟨a,ha,r⟩,c,hc,s⟩
    have l := r c hc
    have m := s a ha
    omega
  rcases rSmaller _ _ d i j with l|l
  · have h : ¬rSmall x.2 x.1 := fun v => t ⟨l,v⟩
    simp [pUnordered,pOrient,l,h]
  · have h : ¬rSmall x.1 x.2 := fun v => t ⟨v,l⟩
    simp [pUnordered,pOrient,l,h]
theorem pUnorderedEq (x y : PairPth) (d : (x.1++x.2).Nodup) (i : x.1≠[]) (j : x.2≠[]) : pUnordered x = pUnordered y ↔ (x.1.Perm y.1 ∧ x.2.Perm y.2) ∨ (x.1.Perm y.2 ∧ x.2.Perm y.1) := by
  constructor
  · intro e
    simp only [pUnordered,pOrient] at e
    split at e <;> split at e <;> rw [pNormEq] at e
    · exact Or.inl e
    · exact Or.inr e
    · exact Or.inr ⟨e.2,e.1⟩
    · exact Or.inl ⟨e.2,e.1⟩
  · rintro (⟨l,r⟩|⟨l,r⟩)
    · exact pOrientEq _ _ l r
    · exact (pOrientSwap x d i j).trans (pOrientEq _ _ r l)
theorem pOrientPerm (ps : PairsPth) : (bothPth ps).Perm (bothPth (ps.map pOrient)) := by
  induction ps with
  | nil => exact .refl _
  | cons x ps ih =>
    rw [List.map_cons]
    rcases x with ⟨a,c⟩
    rw [pOrient]
    split
    · exact ih.append_left c |>.append_left a
    · simp only [bothPth]
      exact (ih.append_left c |>.append_left a).trans (List.perm_append_comm_assoc a c _)
theorem pOriented (b : Times) (n : Nat) (u : Block) (du : u.Nodup) (d : PairPth) (ps : PairsPth) (h : pPartition b n u d ps) : rCode b n u (d::ps.map pOrient) := by
  obtain ⟨p,ne,red,blue⟩ := h
  refine ⟨p.trans ((pOrientPerm ps).append_left d.2 |>.append_left d.1),?_,
    d.1,d.2,_,rfl,red,?_,?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · exact ne x List.mem_cons_self
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
    obtain ⟨l,r⟩ := ne _ (List.mem_cons_of_mem _ hy)
    rw [pOrient]; split
    · exact ⟨l,r⟩
    · exact ⟨r,l⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    rw [pOrient]; split
    · exact blue _ hy
    · exact (blue _ hy).symm
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have m : y∈d::ps := List.mem_cons_of_mem _ hy
    obtain ⟨l,r⟩ := ne _ m
    have v := (rForkInside _ _ du p _ m).2
    rw [pOrient]; split
    · assumption
    · rename_i g; exact (rSmaller _ _ v l r).resolve_left g
theorem pLayerClass (b : Times) (n : Nat) (u : Block) (du : u.Nodup)
    (d : PairPth) (ps : PairsPth) (h : pPartition b n u d ps) (size : ps≠[]) :
    let p := pKey d (ps.map pOrient)
    p∈pLayer b n u (ps.length+1) ∧
      ∀ q∈pHigher b n u, q=p ↔ pNorm q.1=pNorm d ∧
        (q.2.map pUnordered).Perm (ps.map pUnordered) := by
  intro p
  have id : pKey p.1 p.2=p := pKeySelf d (ps.map pOrient)
  have m := pOriented _ _ _ du _ _ h
  have k : pKey p.1 p.2=pKey d (ps.map pOrient) := id
  have len := ((pKeyEq _ _ _ _).mp k).2.length_eq
  simp only [List.length_map] at len
  have ne : p.2 ≠ [] := fun e => size (List.length_eq_zero_iff.mp (by rw [← len,e]; rfl))
  constructor
  · exact List.mem_filter.mpr ⟨(pHigherMem _ _ _ _).mpr
      ⟨ne,id,pTransfer _ _ _ _ _ _ _ k.symm m⟩,beq_iff_eq.mpr (congrArg Nat.succ len)⟩
  · intro q hq
    obtain ⟨_,fix,_,_,a,c,rest,e,_,_,small⟩ := (pHigherMem _ _ _ _).mp hq
    have g : q.2.map pUnordered=q.2.map pNorm := by
      apply List.map_congr_left
      intro x hx
      have w : x∈rest := (List.cons.inj e).2 ▸ hx
      simp [pUnordered,pOrient,small x w]
    rw [g,show ps.map pUnordered=(ps.map pOrient).map pNorm by rw [List.map_map]; rfl,
      ← pKeyEq,fix]
theorem pNormWeight (ps : PairsPth) : pMass (ps.map pNorm) = pMass ps := by
  induction ps with
  | nil => rfl
  | cons d ps ih =>
    have u := (pNormEq _ _).mp (pNormSelf d)
    simp only [pMass,weightPth] at ih
    simp only [pMass,weightPth,List.map_cons,List.flatMap_cons,List.cons_append,List.nil_append,
      List.prod_cons,u.1.length_eq,u.2.length_eq,ih]
theorem pOrientWeight (ps : PairsPth) : pMass (ps.map pOrient) = pMass ps := by
  induction ps with
  | nil => rfl
  | cons d ps ih =>
    simp only [pMass,weightPth] at ih
    rw [List.map_cons,pOrient]
    split <;> simp only [pMass,weightPth,List.map_cons,List.flatMap_cons,List.cons_append,
      List.nil_append,List.prod_cons,ih]
    ac_rfl
theorem pLayerWeight (d : PairPth) (ps : PairsPth) :
    let p := pKey d (ps.map pOrient)
    weightPth (blocksPth p.1 p.2) = weightPth (blocksPth d ps) := by
  intro p
  change pMass (p.1::p.2) = pMass (d::ps)
  let u := d::ps.map pOrient
  have e : (p.1::p.2).Perm (u.map pNorm) :=
    (List.mergeSort_perm ((ps.map pOrient).map pNorm) pLe).cons (pNorm d)
  rw [pMassPerm _ _ e,pNormWeight]
  have g := pOrientWeight ps
  simp only [pMass,weightPth] at g
  simp only [u,pMass,weightPth,List.map_cons,List.flatMap_cons,List.cons_append,
    List.nil_append,List.prod_cons,g]
end Circle
namespace Circle
variable {V : Type} {n : Nat}
def figureThree (t h : Nat → V) (u v w : Block) (common : Bool) :=
  ∃ x y, traceWalk t h x u x ∧ traceWalk t h x v x ∧ traceWalk t h y w y ∧
    y∈u.map t ∧ ((u++v.tail++w.tail).map t).Nodup ∧ (x=y ↔ common=true)
def diagramThree (n : Nat) [NeZero n] (b : Times) (l a c r : Block)
    (common : Bool) (ds : DShape) :=
  dConn l ds ∧ dOK n b ds ∧ ∃ t h : Nat → DVert ds,
    dInc ds Prod.fst t ∧ dInc ds Prod.snd h ∧
    ∃ u v w, u.Perm a ∧ v.Perm c ∧ w.Perm r ∧ figureThree t h u v w common
abbrev keyThree := Blocks × Nat
def marksThree (common : Bool) (u : Block) := if common then [u.headD 0] else u.tail
def codesThree (a c r : Block) (common : Bool) :=
  (wordsPth [a,c,r]).flatMap fun s =>
    (marksThree common (s.headD [])).map (s,·)
def realizationThree (t h : Nat → V) (u v w : Block) (j : Nat) :=
  traceWalk t h (t (u.headD 0)) u (t (u.headD 0)) ∧
  traceWalk t h (t (u.headD 0)) v (t (u.headD 0)) ∧
  traceWalk t h (t j) w (t j) ∧ ((u++v.tail++w.tail).map t).Nodup
def linkThree (ds : DShape) (key : keyThree) :=
  ∃ t h : Nat → DVert ds, dInc ds Prod.fst t ∧ dInc ds Prod.snd h ∧
    ∃ u v w, key.1=[u,v,w] ∧ realizationThree t h u v w key.2
theorem wordsThree (a c r : Block) (s : Blocks) (hs : s∈wordsPth [a,c,r]) : ∃ u v w, s=[u,v,w] ∧ u.Perm a ∧ v.Perm c ∧ w.Perm r := by
  rw [wordsMemPth] at hs
  cases s with
  | nil => contradiction
  | cons u s =>
    cases s with
    | nil => simp [sameBlocksPth] at hs
    | cons v s =>
      cases s with
      | nil => simp [sameBlocksPth] at hs
      | cons w s =>
        cases s with
        | nil =>
          simp only [sameBlocksPth,and_true] at hs
          exact ⟨u,v,w,rfl,hs⟩
        | cons => simp [sameBlocksPth] at hs
theorem codeMemThree (a c r : Block) (common : Bool) (k : keyThree) : k∈codesThree a c r common ↔ ∃ u v w, k.1=[u,v,w] ∧ u.Perm a ∧ v.Perm c ∧ w.Perm r ∧ k.2∈marksThree common u := by
  rw [codesThree,List.mem_flatMap]
  constructor
  · rintro ⟨s,hs,eq⟩
    obtain ⟨u,v,w,rfl,pu,pv,pw⟩ := wordsThree _ _ _ _ hs
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp eq
    exact ⟨_,_,_,rfl,pu,pv,pw,hj⟩
  rintro ⟨u,v,w,e,pu,pv,pw,hj⟩
  exact ⟨[u,v,w],(wordsMemPth _ _).mpr ⟨pu,pv,pw,trivial⟩,
    List.mem_map.mpr ⟨k.2,hj,Prod.ext e.symm rfl⟩⟩
theorem codeCountThree (a c r : Block) (common : Bool) :
    (codesThree a c r common).length = factorial a.length * factorial c.length *
      factorial r.length * (if common then 1 else a.length-1) := by
  rw [codesThree,flatSizePth _ _ (if common then 1 else a.length-1),wordsCountPth]
  · simp [weightPth,Nat.mul_assoc]
  intro s hs
  obtain ⟨u,v,w,rfl,p,_⟩ := wordsThree _ _ _ _ hs
  cases common <;> simp [marksThree,p.length_eq]
theorem codeUniqueThree (a c r : Block) (common : Bool) (d : (a++c++r).Nodup) : (codesThree a c r common).Nodup := by
  obtain ⟨g,dr,_⟩ := List.nodup_append.mp d
  obtain ⟨da,dc,_⟩ := List.nodup_append.mp g
  apply flatUniquePth _ _ (wordsUniquePth _ (by simp [da,dc,dr]))
  · intro s hs
    apply injMapPth _ _ (by simp)
    obtain ⟨u,v,w,rfl,p,_⟩ := wordsThree _ _ _ _ hs
    cases common
    · exact (da.perm p.symm).sublist (List.tail_sublist _)
    simp [marksThree]
  intro s t k hs ht
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
  obtain ⟨j,_,e⟩ := List.mem_map.mp ht
  exact (congrArg Prod.fst e).symm
theorem rootThree (t h : Nat → V) (u : Block) (x y : V) (ne : u≠[]) (tr : traceWalk t h x u y) : x=t (u.headD 0) := by
  cases u with
  | nil => contradiction
  | cons a u => rw [traceWalk] at tr; exact tr.1
theorem headThree (u : Block) (ne : u≠[]) : u.headD 0 ∈ u := by
  cases u with
  | nil => contradiction
  | cons => simp
theorem markThree (common : Bool) (u : Block) (j : Nat) (ne : u≠[]) (d : u.Nodup) : j∈marksThree common u ↔ j∈u ∧ (u.headD 0=j ↔ common=true) := by
  cases u with
  | nil => contradiction
  | cons i u =>
    obtain ⟨e,_⟩ := List.nodup_cons.mp d
    cases common <;> simp [marksThree] <;> grind
theorem tourPermThree (u v w s t : Block) (j : Nat) (cut : u=s++j::t) : (u++v++w).Perm (v++s++w++j::t) := by
  apply List.perm_iff_count.mpr
  intro i
  simp only [cut,List.count_append]
  omega
theorem tourThree (t h : Nat → V) (u v w s z : Block) (j : Nat) (cut : u=s++j::z) (e : realizationThree t h u v w j) : traceWalk t h (t (u.headD 0)) (v++s++w++j::z) (t (u.headD 0)) := by
  obtain ⟨pu,pv,pw,_⟩ := e
  generalize t (u.headD 0)=x at *
  subst u
  obtain ⟨y,p,q⟩ := (trace_join _ _ _ _ _ _).mp pu
  have g : y=t j := (show y=t j ∧ _ from q).1
  subst y
  exact (trace_join _ _ _ _ _ _).mpr ⟨_,(trace_join _ _ _ _ _ _).mpr ⟨_,
    (trace_join _ _ _ _ _ _).mpr ⟨_,pv,p⟩,pw⟩,q⟩
theorem tailRepThree (u v w : Block) (j k : Nat) (ne : u≠[]) (nv : v≠[]) (nw : w≠[]) (hj : j∈u) (hk : k∈u++v++w) : ∃ i∈u++v.tail++w.tail, ∀ {V : Type} (t h : Nat → V), realizationThree t h u v w j → t k=t i := by
  cases v with
  | nil => contradiction
  | cons a v =>
    cases w with
    | nil => contradiction
    | cons b w =>
      simp only [List.mem_append,List.mem_cons] at hk
      rcases hk with (m|(rfl|m))|(rfl|m)
      · exact ⟨k,by simp [m],fun _ _ _ => rfl⟩
      · refine ⟨u.headD 0,by simp only [List.mem_append,headThree _ ne,true_or],?_⟩
        intro V t h e
        exact (rootThree _ _ _ _ _ (by simp) e.2.1).symm
      · exact ⟨k,by simp [m],fun _ _ _ => rfl⟩
      · refine ⟨j,by simp [hj],?_⟩
        intro V t h e
        exact (rootThree _ _ _ _ _ (by simp) e.2.2.1).symm
      exact ⟨k,by simp [m],fun _ _ _ => rfl⟩
theorem fixedShapeThree (l u v w : Block) (j : Nat) (dl : l.Nodup) (p : l.Perm (u++v++w)) (nu : u≠[]) (nv : v≠[]) (nw : w≠[]) (mj : j∈u) (ds es : DShape) (hd : ds∈dShapes l.length l l) (he : es∈dShapes l.length l l) (t h : Nat → DVert ds) (r s : Nat → DVert es) (ht : dInc ds Prod.fst t) (hh : dInc ds Prod.snd h) (hr : dInc es Prod.fst r) (hs : dInc es Prod.snd s) (a : realizationThree t h u v w j) (c : realizationThree r s u v w j) : ds=es := by
  obtain ⟨x,y,g⟩ := List.append_of_mem mj
  refine drawSame l _ dl (p.trans (tourPermThree u v w x y j g))
    (by simp) ds es hd he t h r s ht hh hr hs ?_ _ _
      (tourThree _ _ _ _ _ _ _ _ g a) (tourThree _ _ _ _ _ _ _ _ g c)
  intro i hi k hk
  obtain ⟨d,md,ed⟩ := tailRepThree _ _ _ _ i nu nv nw mj (p.mem_iff.mp hi)
  obtain ⟨e,me,ee⟩ := tailRepThree _ _ _ _ k nu nv nw mj (p.mem_iff.mp hk)
  rw [ed _ _ a,ee _ _ a,ed _ _ c,ee _ _ c]
  exact ⟨fun q => congrArg r (injectTailPth _ _ a.2.2.2 _ _ md me q),
    fun q => congrArg t (injectTailPth _ _ c.2.2.2 _ _ md me q)⟩
theorem traceWordThree (t h : Nat → V) (u v : Block) (d : (u.map t).Nodup) (p : u.Perm v) (x y z : V) (a : traceWalk t h x u y) (c : traceWalk t h x v z) : u=v := by
  induction u generalizing v x with
  | nil => exact p.symm.eq_nil.symm
  | cons i u ih =>
    cases v with
    | nil => simp at p
    | cons j v =>
      rw [traceWalk] at a c
      have ij := injectTailPth t _ d i j (by simp) (p.mem_iff.mpr (by simp))
        (a.1.symm.trans c.1)
      subst j
      exact congrArg (i::·) (ih _ (List.nodup_cons.mp d).2 p.cons_inv _ a.2 c.2)
theorem leafThree (t h : Nat → V) (u v : Block) (x : V) (tr : traceWalk t h x v x) (m : x∈u.map t) (d : ((u++v.tail).map t).Nodup) : (v.map t).Nodup ∧ ∀ y, y∈u.map t → y∈v.map t → y=x := by
  rw [List.map_append] at d
  obtain ⟨_,dv,dis⟩ := List.nodup_append.mp d
  cases v with
  | nil => simp
  | cons i v =>
    rw [traceWalk] at tr
    simp only [List.tail_cons] at dv dis
    rw [List.map_cons,← tr.1]
    refine ⟨List.nodup_cons.mpr ⟨fun h => dis _ m _ h rfl,dv⟩,?_⟩
    intro y hy my
    exact (List.mem_cons.mp my).resolve_right (fun h => dis _ hy _ h rfl)
theorem realizationUniqueThree (t h : Nat → V) (u v w u' v' w' : Block) (j k : Nat) (nu : u≠[]) (nv : v≠[]) (nw : w≠[]) (mj : j∈u) (mk : k∈u') (a : realizationThree t h u v w j) (p : u.Perm u') (q : v.Perm v') (r : w.Perm w') (x y : V) (tu : traceWalk t h x u' x) (tv : traceWalk t h x v' x) (tw : traceWalk t h y w' y) (yk : y=t k) : u=u' ∧ v=v' ∧ w=w' ∧ j=k := by
  obtain ⟨au,av,aw,d⟩ := a
  have d₁ := (List.nodup_append.mp (show ((u++v.tail).map t++w.tail.map t).Nodup
      by rw [← List.map_append]; exact d)).1
  have d₂ : ((u++w.tail).map t).Nodup :=
    d.sublist (((List.sublist_append_left u v.tail).append_right w.tail).map _)
  have du : (u.map t).Nodup := d₁.sublist ((List.sublist_append_left u v.tail).map _)
  have m : t (u.headD 0)∈u.map t := List.mem_map.mpr ⟨_,headThree _ nu,rfl⟩
  obtain ⟨dv,ux⟩ := leafThree t h u v _ av m d₁
  obtain ⟨dw,uy⟩ := leafThree t h u w _ aw (List.mem_map.mpr ⟨_,mj,rfl⟩) d₂
  have start (s l : Block) (e : s.Perm l) (ne : s≠[]) (z : V)
      (tr : traceWalk t h z l z) : z∈s.map t := by
    have nl : l≠[] := fun h => ne (List.length_eq_zero_iff.mp (by rw [e.length_eq,h]; rfl))
    exact List.mem_map.mpr ⟨_,e.mem_iff.mpr (headThree l nl),(rootThree t h _ _ _ nl tr).symm⟩
  have ex := ux x (start _ _ p nu _ tu) (start _ _ q nv _ tv)
  have ey := uy y (List.mem_map.mpr ⟨_,p.mem_iff.mpr mk,yk.symm⟩) (start _ _ r nw _ tw)
  have jk := injectTailPth t u du j k mj (p.mem_iff.mpr mk) (ey.symm.trans yk)
  rw [ex] at tu tv
  rw [ey] at tw
  exact ⟨traceWordThree _ _ _ _ du p _ _ _ au tu,traceWordThree _ _ _ _ dv q _ _ _ av tv,
    traceWordThree _ _ _ _ dw r _ _ _ aw tw,jk⟩
theorem linkDataThree (ds : DShape) (u v w : Block) (j : Nat) (r : linkThree ds ([u,v,w],j)) : ∃ t h : Nat → DVert ds, dInc ds Prod.fst t ∧ dInc ds Prod.snd h ∧ realizationThree t h u v w j := by
  obtain ⟨t,h,ht,hh,s,y,z,e,k⟩ := r
  simp only [List.cons.injEq] at e
  obtain ⟨rfl,rfl,rfl,_⟩ := e
  exact ⟨t,h,ht,hh,k⟩
theorem keyUniqueThree (l u v w u' v' w' : Block) (j k : Nat) (p : l.Perm (u++v++w)) (nu : u≠[]) (nv : v≠[]) (nw : w≠[]) (mj : j∈u) (mk : k∈u') (pu : u.Perm u') (pv : v.Perm v') (pw : w.Perm w') (ds : DShape) (hd : ds∈dShapes l.length l l) (d : linkThree ds ([u,v,w],j)) (e : linkThree ds ([u',v',w'],k)) : ([u,v,w],j)=([u',v',w'],k) := by
  obtain ⟨t,h,ht,hh,a⟩ := linkDataThree _ _ _ _ _ d
  obtain ⟨r,s,hr,hs,c⟩ := linkDataThree _ _ _ _ _ e
  obtain ⟨x,y,_⟩ := dShape_data _ _ _ _ hd
  have p' := p.trans ((pu.append pv).append pw)
  have same : sameOnPth (u'++v'++w') r s t h := by
    intro i hi
    exact ⟨rIncAgree _ _ _ x _ _ hr ht _ (p'.mem_iff.mpr hi),
      rIncAgree _ _ _ y _ _ hs hh _ (p'.mem_iff.mpr hi)⟩
  have tu := keepTracePth u' r s t h _ _ c.1 (fun _ h => same _ (by simp [h]))
  have tv := keepTracePth v' r s t h _ _ c.2.1 (fun _ h => same _ (by simp [h]))
  have tw := keepTracePth w' r s t h _ _ c.2.2.1 (fun _ h => same _ (by simp [h]))
  obtain ⟨rfl,rfl,rfl,rfl⟩ := realizationUniqueThree _ _ _ _ _ _ _ _ _ _
    nu nv nw mj mk a pu pv pw _ _ tu tv tw (same k (by simp [mk])).1.symm
  rfl
theorem tourSubThree (u v w : Block) :
    (u++v.tail++w.tail).Sublist (u++v++w) :=
  ((List.tail_sublist v).append_left u).append (List.tail_sublist w)
theorem buildThree [NeZero n] (b : Times) (l u v w : Block) (j : Nat) (dl : l.Nodup) (p : l.Perm (u++v++w)) (mj : j∈u) (wu : wtPth b u=n) (wv : wtPth b v=n) (ww : wtPth b w=n) : ∃ ds∈dShapes l.length l l, dConn l ds ∧ dOK n b ds ∧ linkThree ds ([u,v,w],j) := by
  have nu : u≠[] := by rintro rfl; exact NeZero.ne n wu.symm
  have nv : v≠[] := by rintro rfl; exact NeZero.ne n wv.symm
  have nw : w≠[] := by rintro rfl; exact NeZero.ne n ww.symm
  obtain ⟨d,dw,ew⟩ := List.nodup_append.mp (dl.perm p)
  obtain ⟨du,dv,ev⟩ := List.nodup_append.mp d
  let x : SitePth n := (0,u.headD 0)
  have loop (z : SitePth n) (a : Block) (e : wtPth b a=n) :
      z.1=z.1+Fin.ofNat n (wtPth b a) := by
    rw [e,show Fin.ofNat n n=0 from Fin.ext (Nat.mod_self n),Fin.add_zero]
  obtain ⟨tu,hu,qu,_,r,iu⟩ := drawLegPth b u du nu x x (loop x u wu)
    (fun _ => ((0:Fin n),0)) (fun i => (0+Fin.ofNat n (b i),0)) (fun _ => rfl)
  have root (i) (hi : i∈u) : (tu i).2=i := by
    cases u with
    | nil => contradiction
    | cons a u =>
      rcases List.mem_cons.mp hi with e|e
      · subst i
        rw [← (show x=tu a ∧ _ from r).1]
        rfl
      exact iu i e
  obtain ⟨tv,hv,qv,pv,s,iv⟩ := drawLegPth b v dv nv x x (loop x v wv) tu hu qu
  let y := tv j
  obtain ⟨t,h,q,pw,m,iw⟩ := drawLegPth b w dw nw y y (loop y w ww) tv hv qv
  have vKeep : sameOnPth u tu hu tv hv := fun i hi => pv i (fun g => ev i hi i g rfl)
  have wKeep : sameOnPth (u++v) tv hv t h := fun i hi =>
    pw i (fun g => ew i hi i g rfl)
  have ku (i) (hi : i∈u) := wKeep i (List.mem_append.mpr (Or.inl hi))
  have kv (i) (hi : i∈v) := wKeep i (List.mem_append.mpr (Or.inr hi))
  have r' := keepTracePth _ _ _ _ _ _ _ (keepTracePth _ _ _ _ _ _ _ r vKeep) ku
  have s' := keepTracePth _ _ _ _ _ _ _ s kv
  have ex := rootThree _ _ _ _ _ nu r'
  have ey : y=t j := (ku j mj).1.symm
  have names (i) (hi : i∈u++v.tail++w.tail) : (t i).2=i := by
    simp only [List.mem_append] at hi
    rcases hi with (a|a)|a
    · rw [(ku _ a).1,(vKeep _ a).1,root _ a]
    · rw [(kv _ (List.mem_of_mem_tail a)).1,iv _ a]
    exact iw _ a
  have ds := (dl.perm p).sublist (tourSubThree u v w)
  have dn {V : Type} (f : SitePth n → V)
      (inj : ∀ i∈l, ∀ k∈l, f (t i)=f (t k) → t i=t k) :
      ((u++v.tail++w.tail).map (f ∘ t)).Nodup := by
    have sub := (tourSubThree u v w).subset.trans p.symm.subset
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ ds
    intro i k hi hk ne e
    have g := inj i (sub hi) k (sub hk) e
    exact ne ((names _ hi).symm.trans ((congrArg Prod.snd g).trans (names _ hk)))
  rw [ex] at r' s'
  rw [ey] at m
  have a : realizationThree t h u v w j := ⟨r',s',m,dn id (fun _ _ _ _ e => e)⟩
  obtain ⟨c,z,g⟩ := List.append_of_mem mj
  have tr := tourThree _ _ _ _ _ _ _ _ g a
  obtain ⟨D,hD,con,ok,f,ht,hh,inj⟩ := drawConstruct b l dl _
    (p.trans (tourPermThree _ _ _ _ _ _ g)) (by simp) t h _ tr q
  exact ⟨D,hD,con,ok,_,_,ht,hh,u,v,w,rfl,drawTrace_map t h f _ _ _ r',
    drawTrace_map t h f _ _ _ s',drawTrace_map t h f _ _ _ m,dn f inj⟩
theorem verticesUniqueThree (l : Block) (dl : l.Nodup) (ds : DShape) (hd : ds∈dShapes l.length l l) : ds.Nodup := by
  obtain ⟨p,_,v⟩ := dShape_data _ _ _ _ hd
  have k := (List.pairwise_flatMap.mp (dl.perm p)).2
  refine List.Pairwise.imp_of_mem ?_ k
  intro a c ha _ dis eq
  subst c
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ (v _ ha).1
  exact dis i hi i hi rfl
theorem weightProductThree (ds : DShape) (nd : ds.Nodup) (x y : DVtx)
    (hx : x∈ds) (hy : y∈ds)
    (e : ∀ v∈ds, v.1.length=1+(if v=x then 1 else 0)+(if v=y then 1 else 0)) :
    dProd ds=if x=y then 4 else 1 := by
  have prodOne (l : DShape) (v : DVtx) (d : l.Nodup) (k : Int) :
      (l.map (fun z => if z=v then k else 1)).prod=if v∈l then k else 1 := by
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨na,h⟩ := List.nodup_cons.mp d
      rw [List.map_cons,List.prod_cons,ih h]
      by_cases g : a=v
      · simp [← g,na]
      simp [g,Ne.symm g]
  have prodBoth (l : DShape) (f g : DVtx → Int) :
      (l.map (fun z => f z*g z)).prod=(l.map f).prod*(l.map g).prod := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.prod_cons,ih]
      ac_rfl
  unfold dProd
  by_cases h : x=y
  · subst y
    have p : ds.map (fun v => dWeight v.1.length)=ds.map (fun v => if v=x then 4 else 1) := by
      apply List.map_congr_left
      intro v hv
      rw [e v hv]
      split <;> rfl
    rw [p,prodOne _ _ nd]
    simp [hx]
  let f (a v : DVtx) := if v=a then (-1:Int) else 1
  have p : ds.map (fun v => dWeight v.1.length)=ds.map (fun v => f x v*f y v) := by
    apply List.map_congr_left
    intro v hv
    rw [e v hv]
    unfold f
    by_cases a : v=x
    · subst v; simp [h,dWeight]
    by_cases c : v=y
    · subst v; simp [a,dWeight]
    simp [a,c,dWeight]
  rw [p,prodBoth]
  unfold f
  rw [prodOne _ _ nd,prodOne _ _ nd]
  simp [h,hx,hy]
theorem weightThree (l u v w : Block) (j : Nat)
    (dl : l.Nodup) (p : l.Perm (u++v++w)) (nu : u≠[]) (nv : v≠[]) (nw : w≠[]) (mj : j∈u)
    (ds : DShape) (hd : ds∈dShapes l.length l l)
    (d : linkThree ds ([u,v,w],j)) :
    dProd ds=if u.headD 0=j then 4 else 1 := by
  obtain ⟨t,h,ht,hh,a⟩ := linkDataThree _ _ _ _ _ d
  let x := t (u.headD 0)
  let y := t j
  have pp : l.Perm (v.headD 0::w.headD 0::(u++v.tail++w.tail)) := by
    apply p.trans
    cases v with
    | nil => contradiction
    | cons i v =>
      cases w with
      | nil => contradiction
      | cons k w =>
        apply List.perm_iff_count.mpr
        intro z
        simp only [List.headD_cons,List.tail_cons,List.count_cons,List.count_append]
        omega
  have e (z : DVert ds) : z.val.1.length =
      1+(if z=x then 1 else 0)+(if z=y then 1 else 0) := by
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ ((dShape_data _ _ _ _ hd).2.2 _ z.property).1
    have mi := (dShape_support _ _ hd _ z.property).1 hi
    obtain ⟨k,mk,g⟩ := tailRepThree u v w j i nu nv nw mj (p.mem_iff.mp mi)
    have mz : z∈(u++v.tail++w.tail).map t :=
      List.mem_map.mpr ⟨k,mk,(g _ _ a).symm.trans (ht _ _ hi)⟩
    have z₁ := rootThree _ _ _ _ _ nv a.2.1
    have z₂ := rootThree _ _ _ _ _ nw a.2.2.1
    rw [← rOutCount ds l hd dl t ht z,(pp.map t).count_eq]
    simp only [List.map_cons,List.count_cons,beq_iff_eq,← z₁,← z₂,
      a.2.2.2.count,mz,ite_true,x,y]
    grind
  have sub (i) (hi : i∈u) : i∈u++v.tail++w.tail := by simp [hi]
  have xy : x.val=y.val ↔ u.headD 0=j := by
    exact ⟨fun h => injectTailPth _ _ a.2.2.2 _ _ (sub _ (headThree _ nu)) (sub _ mj)
      (Subtype.ext h),fun h => congrArg (fun i => (t i).val) h⟩
  rw [weightProductThree ds (verticesUniqueThree l dl ds hd) x.val y.val x.property y.property]
  · simp only [xy]
  intro v hv
  have g := e ⟨v,hv⟩
  simpa only [Subtype.ext_iff] using g
theorem figMarkThree (t h : Nat → V) (u v w : Block) (common : Bool) (nu : u≠[]) (du : u.Nodup) : figureThree t h u v w common ↔ ∃ j∈marksThree common u, realizationThree t h u v w j := by
  constructor
  · rintro ⟨x,y,pu,pv,pw,my,d,eq⟩
    obtain ⟨j,mj,hj⟩ := List.mem_map.mp my
    have e := rootThree _ _ _ _ _ nu pu
    subst x y
    have g : (u.headD 0=j ↔ common=true) := by
      rw [← eq]
      exact ⟨congrArg t,injectTailPth _ _ d _ _
        (by simp only [List.mem_append,headThree _ nu,true_or]) (by simp [mj])⟩
    exact ⟨j,(markThree common _ _ nu du).mpr ⟨mj,g⟩,pu,pv,pw,d⟩
  rintro ⟨j,m,pu,pv,pw,d⟩
  obtain ⟨mj,g⟩ := (markThree common _ _ nu du).mp m
  refine ⟨_,_,pu,pv,pw,List.mem_map.mpr ⟨_,mj,rfl⟩,d,?_⟩
  rw [← g]
  exact ⟨injectTailPth _ _ d _ _
    (by simp only [List.mem_append,headThree _ nu,true_or]) (by simp [mj]),congrArg t⟩
theorem memDataThree (a c r : Block) (common : Bool) (key : keyThree) (h : key∈codesThree a c r common) (d : (a++c++r).Nodup) (na : a≠[]) (nc : c≠[]) (nr : r≠[]) : ∃ u v w j, key=([u,v,w],j) ∧ u.Perm a ∧ v.Perm c ∧ w.Perm r ∧ u≠[] ∧ v≠[] ∧ w≠[] ∧ j∈u ∧ (u.headD 0=j ↔ common=true) := by
  obtain ⟨u,v,w,eq,pu,pv,pw,k⟩ := (codeMemThree _ _ _ _ _).mp h
  have da := (List.nodup_append.mp (List.nodup_append.mp d).1).1
  have nu : u≠[] := by rintro rfl; exact na pu.symm.eq_nil
  have nv : v≠[] := by rintro rfl; exact nc pv.symm.eq_nil
  have nw : w≠[] := by rintro rfl; exact nr pw.symm.eq_nil
  exact ⟨u,v,w,key.2,Prod.ext eq rfl,pu,pv,pw,nu,nv,nw,
    (markThree _ _ _ nu (da.perm pu.symm)).mp k⟩
theorem shapeTotalThree [NeZero n] (b : Times) (l a c r : Block) (common : Bool)
    (dl : l.Nodup) (p : l.Perm (a++c++r))
    (wa : wtPth b a=n) (wc : wtPth b c=n) (wr : wtPth b r=n)
    (f : DShape → Int) (k : Int)
    (eq : ∀ ds∈dShapes l.length l l, dProd ds=(if common then 4 else 1) → f ds=k)
    [∀ ds, Decidable (diagramThree n b l a c r common ds)] :
    tot (dShapes l.length l l) (fun ds => if diagramThree n b l a c r common ds then f ds else 0) =
      k*((factorial a.length * factorial c.length * factorial r.length *
          (if common then 1 else a.length-1) : Nat) : Int) := by
  have d := dl.perm p
  have da := (List.nodup_append.mp (List.nodup_append.mp d).1).1
  have na : a≠[] := by rintro rfl; exact NeZero.ne n wa.symm
  have nc : c≠[] := by rintro rfl; exact NeZero.ne n wc.symm
  have nr : r≠[] := by rintro rfl; exact NeZero.ne n wr.symm
  have data := fun key h => memDataThree a c r common key h d na nc nr
  rw [← codeCountThree,← pConst]
  apply pDouble _ _ _ _ _ linkThree (dShapes_nd _ _ _ dl dl) (codeUniqueThree _ _ _ _ d)
  · rintro ds _ ⟨_,_,t,h,ht,hh,u,v,w,pu,pv,pw,g⟩
    have nu : u≠[] := by rintro rfl; exact na pu.symm.eq_nil
    obtain ⟨j,mj,y⟩ := (figMarkThree t h _ _ _ _ nu (da.perm pu.symm)).mp g
    exact ⟨([u,v,w],j),(codeMemThree _ _ _ _ _).mpr ⟨_,_,_,rfl,pu,pv,pw,mj⟩,
      t,h,ht,hh,_,_,_,rfl,y⟩
  · intro ds hd _ s hs z hz ms mz
    obtain ⟨u,v,w,j,rfl,pu,pv,pw,nu,nv,nw,mj,_⟩ := data s hs
    obtain ⟨u',v',w',j',rfl,pu',pv',pw',_,_,_,mj',_⟩ := data z hz
    exact keyUniqueThree _ _ _ _ _ _ _ _ _
      (p.trans ((pu.append pv).append pw).symm) nu nv nw mj mj'
      (pu.trans pu'.symm) (pv.trans pv'.symm) (pw.trans pw'.symm) _ hd ms mz
  · intro s hs
    obtain ⟨u,v,w,j,rfl,pu,pv,pw,nu,nv,nw,mj,cj⟩ := data s hs
    have y := p.trans ((pu.append pv).append pw).symm
    have zu : wtPth b u=n := (time_weight _ _ _ pu).trans wa
    have zv : wtPth b v=n := (time_weight _ _ _ pv).trans wc
    have zw : wtPth b w=n := (time_weight _ _ _ pw).trans wr
    obtain ⟨ds,hd,con,ok,m⟩ := buildThree b _ _ _ _ _ dl y mj zu zv zw
    obtain ⟨t,h,ht,hh,g⟩ := linkDataThree _ _ _ _ _ m
    have du := da.perm pu.symm
    have fig := (figMarkThree t h u v w common nu du).mpr
      ⟨j,(markThree _ _ _ nu du).mpr ⟨mj,cj⟩,g⟩
    refine ⟨ds,hd,⟨con,ok,t,h,ht,hh,u,v,w,pu,pv,pw,fig⟩,m,eq _ hd ?_⟩
    rw [weightThree _ _ _ _ _ dl y nu nv nw mj ds hd m]
    simp only [cj]
  intro s hs ds hd es he _ _ m g
  obtain ⟨u,v,w,j,rfl,pu,pv,pw,nu,nv,nw,mj,_⟩ := data s hs
  obtain ⟨t,h,ht,hh,x⟩ := linkDataThree _ _ _ _ _ m
  obtain ⟨t',h',ht',hh',x'⟩ := linkDataThree _ _ _ _ _ g
  exact fixedShapeThree _ _ _ _ _ dl (p.trans ((pu.append pv).append pw).symm) nu nv nw mj
    ds es hd he _ _ _ _ ht hh ht' hh' x x'
open scoped Classical in
theorem shapeCountThree [NeZero n] (b : Times) (l a c r : Block) (common : Bool)
    (dl : l.Nodup) (p : l.Perm (a++c++r))
    (wa : wtPth b a=n) (wc : wtPth b c=n) (wr : wtPth b r=n) :
    ((dShapes l.length l l).filter fun ds => decide (diagramThree n b l a c r common ds)).length =
      factorial a.length * factorial c.length * factorial r.length *
      (if common then 1 else a.length-1) := by
  have eq := shapeTotalThree b _ _ _ _ common dl p wa wc wr (fun _ => 1) 1 (fun _ _ _ => rfl)
  have z := pConst ((dShapes l.length l l).filter fun ds =>
    decide (diagramThree n b l a c r common ds)) 1
  rw [dTot_filter] at z
  simp only [decide_eq_true_eq,Int.one_mul] at z eq
  exact Int.ofNat_inj.mp (z.symm.trans eq)
open scoped Classical in
theorem shapeWeightThree [NeZero n] (b : Times) (l a c r : Block) (common : Bool)
    (dl : l.Nodup) (p : l.Perm (a++c++r))
    (wa : wtPth b a=n) (wc : wtPth b c=n) (wr : wtPth b r=n) :
    tot (dShapes l.length l l)
      (fun ds => if diagramThree n b l a c r common ds then dProd ds else 0) =
      (if common then 4 else 1) * ((factorial a.length * factorial c.length * factorial r.length *
      (if common then 1 else a.length-1) : Nat) : Int) :=
  shapeTotalThree b _ _ _ _ common dl p wa wc wr dProd _ (fun _ _ h => h)
def patternThree (t : Nat → V) (u v w : Block) (common : Bool) : Prop :=
  if common then ∃ z, z∈u.map t ∧ z∈v.map t ∧ z∈w.map t else centralFew t u v w
def geometricThree (n : Nat) [NeZero n] (b : Times) (l a c r : Block)
    (common : Bool) (ds : DShape) :=
  dConn l ds ∧ dOK n b ds ∧ ∃ t h : Nat → DVert ds,
    dInc ds Prod.fst t ∧ dInc ds Prod.snd h ∧
    ∃ u v w, u.Perm a ∧ v.Perm c ∧ w.Perm r ∧ simplePth t h u ∧
      simplePth t h v ∧ simplePth t h w ∧ patternThree t u v w common
theorem memberRootThree (t h : Nat → V) (u : Block) (x : V) (ne : u≠[])
    (tr : traceWalk t h x u x) : x∈u.map t :=
  List.mem_map.mpr ⟨_,headThree _ ne,(rootThree _ _ _ _ _ ne tr).symm⟩
theorem memberTailThree (t h : Nat → V) (u : Block) (x : V) (ne : u≠[]) (tr : traceWalk t h x u x) : u.map t=x::u.tail.map t := by
  cases u with
  | nil => contradiction
  | cons i u =>
    rw [traceWalk] at tr
    simp [tr.1]
theorem figurePatternThree (t h : Nat → V) (u v w : Block) (common : Bool) (nu : u≠[]) (nv : v≠[]) (nw : w≠[]) (a : figureThree t h u v w common) : simplePth t h u ∧ simplePth t h v ∧ simplePth t h w ∧ patternThree t u v w common := by
  obtain ⟨x,y,pu,pv,pw,my,d,eq⟩ := a
  have mx := memberRootThree _ _ _ _ nu pu
  have dx := memberRootThree _ _ _ _ nv pv
  have dy := memberRootThree _ _ _ _ nw pw
  have d₁ : ((u++v.tail).map t).Nodup :=
    d.sublist ((List.sublist_append_left (u++v.tail) w.tail).map _)
  have d₂ : ((u++w.tail).map t).Nodup :=
    d.sublist (((List.sublist_append_left u v.tail).append_right w.tail).map _)
  have du : (u.map t).Nodup := d₁.sublist ((List.sublist_append_left u v.tail).map _)
  obtain ⟨dv,hx⟩ := leafThree _ _ _ _ _ pv mx d₁
  obtain ⟨dw,hy⟩ := leafThree _ _ _ _ _ pw my d₂
  refine ⟨⟨nu,du,x,pu⟩,⟨nv,dv,x,pv⟩,⟨nw,dw,y,pw⟩,?_⟩
  rw [patternThree]
  split
  · rename_i e
    exact ⟨x,mx,dx,(eq.mpr e).symm ▸ dy⟩
  rename_i ne
  have xy : x≠y := fun h => ne (eq.mp h)
  refine ⟨⟨x,y,⟨mx,dx⟩,⟨my,dy⟩,xy⟩,?_⟩
  rintro ⟨z,zv,zw⟩
  have zx : z≠x := fun e => xy (e ▸ hy _ (e.symm ▸ mx) zw)
  have zy : z≠y := fun e => xy (hx _ (e.symm ▸ my) zv |>.symm.trans e)
  rw [memberTailThree _ _ _ _ nv pv,List.mem_cons] at zv
  rw [memberTailThree _ _ _ _ nw pw,List.mem_cons] at zw
  rw [List.map_append,List.map_append (l₁:=u)] at d
  exact (List.nodup_append.mp d).2.2 z (List.mem_append.mpr (Or.inr (zv.resolve_left zx)))
    z (zw.resolve_left zy) rfl
theorem noExtraThree (t h : Nat → V) (u v w : Block) (common : Bool) (a : simplePth t h u) (c : simplePth t h v) (r : simplePth t h w) (x y : V) (tu : traceWalk t h x u x) (tv : traceWalk t h x v x) (tw : traceWalk t h y w y) (my : y∈u.map t) (eq : x=y ↔ common=true) (uv : ∀ z, meetsFew t u v z → z=x) (uw : ∀ z, meetsFew t u w z → z=y) (vw : ∀ z, meetsFew t v w z → z=y) : figureThree t h u v w common := by
  have dv := c.2.1
  have dw := r.2.1
  rw [memberTailThree _ _ _ _ c.1 tv,List.nodup_cons] at dv
  rw [memberTailThree _ _ _ _ r.1 tw,List.nodup_cons] at dw
  have iv : v.tail.map t ⊆ v.map t := ((List.tail_sublist _).map _).subset
  have iw : w.tail.map t ⊆ w.map t := ((List.tail_sublist _).map _).subset
  refine ⟨x,y,tu,tv,tw,my,?_,eq⟩
  rw [List.map_append,List.map_append (l₁:=u),List.nodup_append,List.nodup_append]
  refine ⟨⟨a.2.1,dv.2,?_⟩,dw.2,?_⟩
  · intro z hz l hl e
    subst l
    exact dv.1 ((uv _ ⟨hz,iv hl⟩) ▸ hl)
  intro z hz l hl e
  subst l
  have zy := (List.mem_append.mp hz).elim
    (fun g => uw z ⟨g,iw hl⟩) (fun g => vw z ⟨iv g,iw hl⟩)
  exact dw.1 (zy ▸ hl)
theorem baseFigureThree (t h : Nat → V) (u v w : Block) (common : Bool) (a : simplePth t h u) (c : simplePth t h v) (r : simplePth t h w) (k : patternThree t u v w common) (uv : ∀ x y, meetsFew t u v x → meetsFew t u v y → x=y) (uw : ∀ x y, meetsFew t u w x → meetsFew t u w y → x=y) (vw : ∀ x y, meetsFew t v w x → meetsFew t v w y → x=y) : ∃ u' v' w', u.Perm u' ∧ v.Perm v' ∧ w.Perm w' ∧ figureThree t h u' v' w' common := by
  have ex : ∃ x y, meetsFew t u v x ∧ meetsFew t u w y ∧
      (x=y ↔ common=true) ∧ ∀ z, meetsFew t v w z → z=y := by
    cases common with
    | true =>
      obtain ⟨z,zu,zv,zw⟩ := (show ∃ z, z∈u.map t ∧ z∈v.map t ∧ z∈w.map t from k)
      exact ⟨z,z,⟨zu,zv⟩,⟨zu,zw⟩,by simp,fun x g => vw x z g ⟨zv,zw⟩⟩
    | false =>
      obtain ⟨⟨x,y,m,n,ne⟩,g⟩ := (show centralFew t u v w from k)
      exact ⟨x,y,m,n,by simp [ne],fun z h => False.elim (g ⟨z,h⟩)⟩
  obtain ⟨x,y,m,n,eq,extra⟩ := ex
  obtain ⟨u',pu,du,tu⟩ := rotatePth _ _ _ a _ m.1
  obtain ⟨v',pv,dv,tv⟩ := rotatePth _ _ _ c _ m.2
  obtain ⟨w',pw,dw,tw⟩ := rotatePth _ _ _ r _ n.2
  have nu : u'≠[] := fun h => a.1 (pu.trans (by rw [h])).eq_nil
  have nv : v'≠[] := fun h => c.1 (pv.trans (by rw [h])).eq_nil
  have nw : w'≠[] := fun h => r.1 (pw.trans (by rw [h])).eq_nil
  refine ⟨u',v',w',pu,pv,pw,noExtraThree _ _ _ _ _ _
    ⟨nu,du,x,tu⟩ ⟨nv,dv,x,tv⟩ ⟨nw,dw,y,tw⟩ x y tu tv tw
      ((pu.map t).mem_iff.mp n.1) eq ?_ ?_ ?_⟩
  · intro z hz
    exact uv z x ⟨(pu.map t).mem_iff.mpr hz.1,(pv.map t).mem_iff.mpr hz.2⟩ m
  · intro z hz
    exact uw z y ⟨(pu.map t).mem_iff.mpr hz.1,(pw.map t).mem_iff.mpr hz.2⟩ n
  intro z hz
  exact extra z ⟨(pv.map t).mem_iff.mpr hz.1,(pw.map t).mem_iff.mpr hz.2⟩
variable [NeZero n]
theorem meetUniqueThree (b : Times) (l a c r : Block) (dl : l.Nodup) (pos : ∀ i, 0<b i) (few : (familyFew b n l).length ≤ 3) (p : l.Perm (a++c++r)) (wa : wtPth b a=n) (wc : wtPth b c=n) (wr : wtPth b r=n) (ds : DShape) (hd : ds∈dShapes l.length l l) (con : dConn l ds) (ok : dOK n b ds) (t h : Nat → DVert ds) (ht : dInc ds Prod.fst t) (hh : dInc ds Prod.snd h) (a₁ : simplePth t h a) (c₁ : simplePth t h c) (x y : DVert ds) (mx : meetsFew t a c x) (my : meetsFew t a c y) : x=y := by
  have na : l≠[] := by
    intro e
    have s := p.length_eq
    rw [e,List.length_nil,List.length_append,List.length_append] at s
    exact a₁.1 (List.length_eq_zero_iff.mp (by omega))
  obtain ⟨t',h',f,ht',hh',_,_,q⟩ := rIncidence b _ _ hd dl na con ok
  obtain ⟨pa,pc,_⟩ := dShape_data _ _ _ _ hd
  have same : sameOnPth l t h t' h' := fun i hi =>
    ⟨rIncAgree _ _ _ pa _ _ ht ht' i hi,rIncAgree _ _ _ pc _ _ hh hh' i hi⟩
  have ha : a ⊆ l := fun _ h => p.mem_iff.mpr (by simp [h])
  have hc : c ⊆ l := fun _ h => p.mem_iff.mpr (by simp [h])
  have ta : a.map t=a.map t' := List.map_congr_left fun _ h => (same _ (ha h)).1.symm
  have tc : c.map t=c.map t' := List.map_congr_left fun _ h => (same _ (hc h)).1.symm
  obtain ⟨_,_,z,zu⟩ := a₁
  obtain ⟨_,_,w,wv⟩ := c₁
  have atom := tripleAtomicFew b l dl few (fun no => no _ _ _ p wa wc wr)
  have atom' : atomicFew (rLength b n l) n l := by
    intro u v du dv hu hv wu wv
    rw [rLenEq _ _ _ _ hu] at wu
    rw [rLenEq _ _ _ _ hv] at wv
    exact atom _ _ du dv hu hv wu wv
  have e : wtPth (rLength b n l) l=3*n := by
    rw [rLenEq _ _ _ _ (fun _ h => h),
      show wtPth b l=wtPth b (a++c++r) from time_weight _ _ _ p,appendPth,appendPth]
    omega
  unfold meetsFew at mx my
  rw [ta,tc] at mx my
  exact singleMeetingFew _ _ _ _ q (rLenPos _ pos _) _ _ _ _ dl e atom' p
    ((rLenEq _ _ _ _ ha).trans wa)
    ⟨z,keepTracePth _ _ _ _ _ _ _ zu (fun _ h => same _ (ha h))⟩
    ⟨w,keepTracePth _ _ _ _ _ _ _ wv (fun _ h => same _ (hc h))⟩ x y mx my
theorem basedIffThree (b : Times) (l a c r : Block) (common : Bool) (dl : l.Nodup) (pos : ∀ i, 0<b i) (few : (familyFew b n l).length ≤ 3) (p : l.Perm (a++c++r)) (wa : wtPth b a=n) (wc : wtPth b c=n) (wr : wtPth b r=n) (ds : DShape) (hd : ds∈dShapes l.length l l) : diagramThree n b l a c r common ds ↔ geometricThree n b l a c r common ds := by
  constructor
  · rintro ⟨con,ok,t,h,ht,hh,u,v,w,pu,pv,pw,g⟩
    have nu : u≠[] := by
      intro e; have := pu.symm.trans (show u.Perm [] by rw [e]); rw [this.eq_nil] at wa
      exact NeZero.ne n wa.symm
    have nv : v≠[] := by
      intro e; have := pv.symm.trans (show v.Perm [] by rw [e]); rw [this.eq_nil] at wc
      exact NeZero.ne n wc.symm
    have nw : w≠[] := by
      intro e; have := pw.symm.trans (show w.Perm [] by rw [e]); rw [this.eq_nil] at wr
      exact NeZero.ne n wr.symm
    exact ⟨con,ok,t,h,ht,hh,u,v,w,pu,pv,pw,figurePatternThree _ _ _ _ _ _ nu nv nw g⟩
  rintro ⟨con,ok,t,h,ht,hh,u,v,w,pu,pv,pw,a₁,c₁,r₁,g⟩
  have wu : wtPth b u=n := (time_weight _ _ _ pu).trans wa
  have wv : wtPth b v=n := (time_weight _ _ _ pv).trans wc
  have ww : wtPth b w=n := (time_weight _ _ _ pw).trans wr
  have q := p.trans ((pu.append pv).append pw).symm
  have qv := rotateTripleFew _ _ _ _ q
  have qw := rotateTripleFew _ _ _ _ qv
  have uv := meetUniqueThree _ _ _ _ _ dl pos few q wu wv ww _ hd con ok _ _ ht hh a₁ c₁
  have vw := meetUniqueThree _ _ _ _ _ dl pos few qv wv ww wu _ hd con ok _ _ ht hh c₁ r₁
  have wu' := meetUniqueThree _ _ _ _ _ dl pos few qw ww wu wv _ hd con ok _ _ ht hh r₁ a₁
  obtain ⟨u',v',w',ku,kv,kw,fig⟩ := baseFigureThree _ _ _ _ _ _ a₁ c₁ r₁ g uv
    (fun x y mx my => wu' x y mx.symm my.symm) vw
  exact ⟨con,ok,t,h,ht,hh,u',v',w',ku.symm.trans pu,kv.symm.trans pv,kw.symm.trans pw,fig⟩
open scoped Classical in
noncomputable def diagramsThree (n : Nat) [NeZero n] (b : Times) (l a c r : Block)
    (common : Bool) :=
  (dShapes l.length l l).filter fun ds => decide (geometricThree n b l a c r common ds)
theorem geometricCountThree (b : Times) (l a c r : Block) (common : Bool) (dl : l.Nodup)
    (pos : ∀ i, 0<b i) (few : (familyFew b n l).length ≤ 3)
    (p : l.Perm (a++c++r)) (wa : wtPth b a=n) (wc : wtPth b c=n) (wr : wtPth b r=n) :
    (diagramsThree n b l a c r common).length =
      factorial a.length * factorial c.length * factorial r.length *
      (if common then 1 else a.length-1) ∧
    tot (diagramsThree n b l a c r common) dProd =
      (if common then 4 else 1) * ((factorial a.length * factorial c.length * factorial r.length *
      (if common then 1 else a.length-1) : Nat) : Int) := by
  classical
  have e : diagramsThree n b l a c r common =
      (dShapes l.length l l).filter fun ds => decide (diagramThree n b l a c r common ds) := by
    apply List.filter_congr
    intro ds hd
    simp only [basedIffThree b _ _ _ _ common dl pos few p wa wc wr ds hd]
  rw [e]
  refine ⟨shapeCountThree b _ _ _ _ common dl p wa wc wr,?_⟩
  rw [dTot_filter,← shapeWeightThree b l a c r common dl p wa wc wr]
  simp only [decide_eq_true_eq]
theorem commonThree (b : Times) (l a c r : Block) (dl : l.Nodup) (pos : ∀ i, 0<b i) (few : (familyFew b n l).length ≤ 3) (p : l.Perm (a++c++r)) (wa : wtPth b a=n) (wc : wtPth b c=n) (wr : wtPth b r=n) : (diagramsThree n b l a c r true).length = factorial a.length * factorial c.length * factorial r.length ∧ tot (diagramsThree n b l a c r true) dProd = 4*(factorial a.length:Int)*factorial c.length*factorial r.length := by
  simpa [Int.mul_assoc] using geometricCountThree _ _ _ _ _ true dl pos few p wa wc wr
theorem centralThree (b : Times) (l a c r : Block) (dl : l.Nodup) (pos : ∀ i, 0<b i) (few : (familyFew b n l).length ≤ 3) (p : l.Perm (a++c++r)) (wa : wtPth b a=n) (wc : wtPth b c=n) (wr : wtPth b r=n) : (diagramsThree n b l a c r false).length = factorial (a.length-1)*a.length*(a.length-1)* factorial c.length*factorial r.length ∧ tot (diagramsThree n b l a c r false) dProd = ((diagramsThree n b l a c r false).length:Int) := by
  obtain ⟨h,g⟩ := geometricCountThree _ _ _ _ _ false dl pos few p wa wc wr
  have ha : 0<a.length := List.length_pos_iff.mpr (by rintro rfl; exact NeZero.ne n wa.symm)
  rw [h,g,← slackCyclePth _ ha,cycPth]
  simp only [Bool.false_eq_true,ite_false,Int.one_mul,and_true]
  ac_rfl
def anyThree (n : Nat) [NeZero n] (b : Times) (l : Block) (ds : DShape) :=
  dConn l ds ∧ dOK n b ds ∧ ∃ t h : Nat → DVert ds,
    dInc ds Prod.fst t ∧ dInc ds Prod.snd h ∧
    ∃ u v w, l.Perm (u++v++w) ∧ simplePth t h u ∧ simplePth t h v ∧ simplePth t h w
theorem cycleMoveThree (t h r s : Nat → V) (l u : Block) (eq : sameOnPth l t h r s) (sub : u ⊆ l) (a : simplePth t h u) : simplePth r s u := by
  obtain ⟨ne,d,x,q⟩ := a
  have e : u.map t=u.map r := List.map_congr_left fun _ m => (eq _ (sub m)).1.symm
  exact ⟨ne,e ▸ d,x,keepTracePth _ _ _ _ _ _ _ q (fun _ m => eq _ (sub m))⟩
theorem cyclePickThree (b : Times) (l u v w : Block) (dl : l.Nodup) (atom : atomicFew b n l) (p : l.Perm (u++v++w)) (wu : wtPth b u=n) (wv : wtPth b v=n) (ww : wtPth b w=n) (t h : Nat → V) (a : simplePth t h u) (c : simplePth t h v) (r : simplePth t h w) (s : Block) (ds : s.Nodup) (hs : s ⊆ l) (ws : wtPth b s=n) : ∃ z, z.Perm s ∧ simplePth t h z := by
  have ns : s≠[] := by rintro rfl; exact NeZero.ne n ws.symm
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ ns
  obtain ⟨duv,dw,_⟩ := List.nodup_append.mp (dl.perm p)
  obtain ⟨du,dv,_⟩ := List.nodup_append.mp duv
  have k := p.mem_iff.mp (hs hi)
  simp only [List.mem_append] at k
  rcases k with (m|m)|m
  · exact ⟨u,atom _ _ du ds (fun _ h => p.mem_iff.mpr (by simp [h])) hs wu ws i m hi,a⟩
  · exact ⟨v,atom _ _ dv ds (fun _ h => p.mem_iff.mpr (by simp [h])) hs wv ws i m hi,c⟩
  exact ⟨w,atom _ _ dw ds (fun _ h => p.mem_iff.mpr (by simp [h])) hs ww ws i m hi,r⟩
theorem cycleMassThree (b : Times) (l u v w : Block) (pos : ∀ i, 0<b i) (mass : wtPth b l=3*n) (p : l.Perm (u++v++w)) (t h : Nat → V) (f : V → Fin n) (q : respects t h (fun i => Fin.ofNat n (rLength b n l i)) f) (a : simplePth t h u) (c : simplePth t h v) (r : simplePth t h w) : wtPth b u=n ∧ wtPth b v=n ∧ wtPth b w=n := by
  have low (s : Block) (sub : s ⊆ l) (z : simplePth t h s) : n ≤ wtPth b s := by
    rw [← rLenEq _ _ _ _ sub]
    exact (simpleMassPth _ _ _ _ q (rLenPos _ pos _) _ z).1
  have la := low u (fun _ h => p.mem_iff.mpr (by simp [h])) a
  have lc := low v (fun _ h => p.mem_iff.mpr (by simp [h])) c
  have lr := low w (fun _ h => p.mem_iff.mpr (by simp [h])) r
  have e : wtPth b l=wtPth b (u++v++w) := time_weight _ _ _ p
  rw [appendPth,appendPth] at e
  omega
theorem rawOfRoleThree (b : Times) (l a c r : Block) (p : l.Perm (a++c++r)) (common : Bool) (ds : DShape) (g : geometricThree n b l a c r common ds) : anyThree n b l ds := by
  obtain ⟨con,ok,t,h,ht,hh,u,v,w,pu,pv,pw,tu,tv,tw,_⟩ := g
  exact ⟨con,ok,t,h,ht,hh,u,v,w,p.trans ((pu.append pv).append pw).symm,tu,tv,tw⟩
theorem forcedSetsThree (b : Times) (l a c r : Block) (dl : l.Nodup) (pos : ∀ i, 0<b i) (few : (familyFew b n l).length ≤ 3) (p : l.Perm (a++c++r)) (wa : wtPth b a=n) (wc : wtPth b c=n) (wr : wtPth b r=n) (ds : DShape) (hd : ds∈dShapes l.length l l) (g : anyThree n b l ds) : ∃ t h : Nat → DVert ds, dInc ds Prod.fst t ∧ dInc ds Prod.snd h ∧ ∃ x y z, x.Perm a ∧ y.Perm c ∧ z.Perm r ∧ simplePth t h x ∧ simplePth t h y ∧ simplePth t h z ∧ shapesFew t x y z := by
  obtain ⟨con,ok,t',h',ht',hh',u,v,w,k,U,V',W⟩ := g
  have mass : wtPth b l=3*n := by
    rw [show wtPth b l=wtPth b (a++c++r) from time_weight _ _ _ p,appendPth,appendPth]
    omega
  have ne : l≠[] := by
    intro e
    rw [e,show wtPth b []=0 by rfl] at mass
    have := Nat.pos_of_ne_zero (NeZero.ne n)
    omega
  obtain ⟨t,h,f,ht,hh,bal,conn,q⟩ := rIncidence b _ _ hd dl ne con ok
  obtain ⟨e,j,_⟩ := dShape_data _ _ _ _ hd
  have same : sameOnPth l t' h' t h := fun i hi =>
    ⟨rIncAgree _ _ _ e _ _ ht' ht _ hi,rIncAgree _ _ _ j _ _ hh' hh _ hi⟩
  have tu := cycleMoveThree _ _ _ _ _ _ same (fun _ m => k.mem_iff.mpr (by simp [m])) U
  have tv := cycleMoveThree _ _ _ _ _ _ same (fun _ m => k.mem_iff.mpr (by simp [m])) V'
  have tw := cycleMoveThree _ _ _ _ _ _ same (fun _ m => k.mem_iff.mpr (by simp [m])) W
  obtain ⟨wu,wv,ww⟩ := cycleMassThree _ _ _ _ _ pos mass k _ _ _ q tu tv tw
  have atom := tripleAtomicFew b l dl few (fun no => no _ _ _ p wa wc wr)
  have pick := cyclePickThree _ _ _ _ _ dl atom k wu wv ww _ _ tu tv tw
  obtain ⟨dac,dr,_⟩ := List.nodup_append.mp (dl.perm p)
  obtain ⟨da,dc,_⟩ := List.nodup_append.mp dac
  obtain ⟨x,hx,tx⟩ := pick _ da (fun _ m => p.mem_iff.mpr (by simp [m])) wa
  obtain ⟨y,hy,ty⟩ := pick _ dc (fun _ m => p.mem_iff.mpr (by simp [m])) wc
  obtain ⟨z,hz,tz⟩ := pick _ dr (fun _ m => p.mem_iff.mpr (by simp [m])) wr
  have p' := p.trans ((hx.append hy).append hz).symm
  have eq : familyFew (rLength b n l) n l = familyFew b n l := by
    apply List.filter_congr
    intro s hs
    rw [rLenEq _ _ _ _ ((subsetFew _ _).mp hs).subset]
  have mass' := (rLenEq b n l l (fun _ h => h)).trans mass
  obtain ⟨vx,vy,vz⟩ := cycleMassThree _ _ _ _ _ pos mass p' _ _ _ q tx ty tz
  have ex := rLenEq b n l x (fun _ m => p'.mem_iff.mpr (by simp [m]))
  have ey := rLenEq b n l y (fun _ m => p'.mem_iff.mpr (by simp [m]))
  have ez := rLenEq b n l z (fun _ m => p'.mem_iff.mpr (by simp [m]))
  exact ⟨t,h,ht,hh,x,y,z,hx,hy,hz,tx,ty,tz,
    threeShapesFew _ _ _ _ q (rLenPos _ pos _) _ _ _ _ dl mass' (by rw [eq]; exact few)
      bal conn p' (ex.trans vx) (ey.trans vy) (ez.trans vz) tx.2.2 ty.2.2 tz.2.2⟩
theorem roleReadThree (b : Times) (l a c r : Block) (common : Bool) (p : l.Perm (a++c++r)) (ds : DShape) (hd : ds∈dShapes l.length l l) (t : Nat → DVert ds) (ht : dInc ds Prod.fst t) (u v w : Block) (pu : u.Perm a) (pv : v.Perm c) (pw : w.Perm r) (g : geometricThree n b l a c r common ds) : patternThree t u v w common := by
  obtain ⟨_,_,s,_,hs,_,u',v',w',pu',pv',pw',_,_,_,k⟩ := g
  have m (x y z : Block) (q : x.Perm z) (q' : y.Perm z) (sub : z ⊆ l) :
      ∀ i, i∈y.map s ↔ i∈x.map t := by
    have e : y.map s=y.map t := List.map_congr_left fun j hj =>
      rIncAgree ds l _ (dShape_data _ _ _ _ hd).1 _ _ ht hs j (sub (q'.mem_iff.mp hj))
    intro i
    rw [e]
    exact ((q'.trans q.symm).map t).mem_iff
  have x := m _ _ _ pu pu' (fun _ h => p.mem_iff.mpr (by simp [h]))
  have y := m _ _ _ pv pv' (fun _ h => p.mem_iff.mpr (by simp [h]))
  have z := m _ _ _ pw pw' (fun _ h => p.mem_iff.mpr (by simp [h]))
  simpa only [patternThree,centralFew,touchFew,meetsFew,x,y,z] using k
theorem patternDisjointThree (t : Nat → V) (a c r : Block) (g : patternThree t a c r false) : ¬patternThree t c r a false ∧ ¬patternThree t r a c false := by
  obtain ⟨⟨x,y,m,p,_⟩,no⟩ := (show centralFew t a c r from g)
  constructor
  · intro k
    exact (show centralFew t c r a from k).2 ⟨_,p.symm⟩
  intro k
  exact (show centralFew t r a c from k).2 ⟨_,m⟩
theorem roleSumThree (t : Nat → V) (u v w : Block) (f : Int) (g : shapesFew t u v w)
    [Decidable (patternThree t u v w true)] [Decidable (patternThree t u v w false)]
    [Decidable (patternThree t v w u false)] [Decidable (patternThree t w u v false)] :
    f=(if patternThree t u v w true then f else 0) +
      (if patternThree t u v w false then f else 0) +
      (if patternThree t v w u false then f else 0) +
      (if patternThree t w u v false then f else 0) := by
  have d (a c r : Block) (x : V) (mx : x∈c.map t) (my : x∈r.map t) :
      ¬patternThree t a c r false := fun k => (show centralFew t a c r from k).2 ⟨x,mx,my⟩
  by_cases common : patternThree t u v w true
  · obtain ⟨x,hx,hy,hz⟩ := (show ∃ x, x∈u.map t ∧ x∈v.map t ∧ x∈w.map t from common)
    simp only [common,d u v w x hy hz,d v w u x hz hx,d w u v x hx hy,ite_true,ite_false,Int.add_zero]
  have alt : patternThree t u v w false ∨ patternThree t v w u false ∨
      patternThree t w u v false := g.resolve_left common
  rw [ite_eq_right common]
  rcases alt with a|a|a
  · obtain ⟨x,y⟩ := patternDisjointThree _ _ _ _ a
    simp only [a,x,y,ite_true,ite_false,Int.add_zero,Int.zero_add]
  · obtain ⟨x,y⟩ := patternDisjointThree _ _ _ _ a
    simp only [a,x,y,ite_true,ite_false,Int.add_zero,Int.zero_add]
  obtain ⟨x,y⟩ := patternDisjointThree _ _ _ _ a
  simp only [a,x,y,ite_true,ite_false,Int.add_zero,Int.zero_add]
open scoped Classical in
theorem partitionThree (b : Times) (l a c r : Block) (dl : l.Nodup)
    (pos : ∀ i, 0<b i) (few : (familyFew b n l).length ≤ 3)
    (p : l.Perm (a++c++r)) (wa : wtPth b a=n) (wc : wtPth b c=n) (wr : wtPth b r=n)
    (ds : DShape) (hd : ds∈dShapes l.length l l) (f : Int) :
    (if anyThree n b l ds then f else 0) =
      (if geometricThree n b l a c r true ds then f else 0) +
      (if geometricThree n b l a c r false ds then f else 0) +
      (if geometricThree n b l c r a false ds then f else 0) +
      (if geometricThree n b l r a c false ds then f else 0) := by
  have pc := rotateTripleFew _ _ _ _ p
  have pr := rotateTripleFew _ _ _ _ pc
  by_cases g : anyThree n b l ds
  · obtain ⟨t,h,ht,hh,u,v,w,pu,pv,pw,tu,tv,tw,k⟩ :=
      forcedSetsThree _ _ _ _ _ dl pos few p wa wc wr _ hd g
    have iffG (a c r x y z : Block) (common : Bool) (q : l.Perm (a++c++r))
        (px : x.Perm a) (py : y.Perm c) (pz : z.Perm r)
        (sx : simplePth t h x) (sy : simplePth t h y) (sz : simplePth t h z) :
        geometricThree n b l a c r common ds ↔ patternThree t x y z common :=
      ⟨roleReadThree b l a c r common q ds hd t ht x y z px py pz,
        fun m => ⟨g.1,g.2.1,t,h,ht,hh,x,y,z,px,py,pz,sx,sy,sz,m⟩⟩
    simp only [g,ite_true,iffG _ _ _ _ _ _ true p pu pv pw tu tv tw,
      iffG _ _ _ _ _ _ false p pu pv pw tu tv tw,iffG _ _ _ _ _ _ false pc pv pw pu tv tw tu,
      iffG _ _ _ _ _ _ false pr pw pu pv tw tu tv]
    exact roleSumThree t u v w f k
  have no (a c r : Block) (q : l.Perm (a++c++r)) (common : Bool) :
      ¬geometricThree n b l a c r common ds := fun h =>
    g (rawOfRoleThree b _ _ _ _ q common ds h)
  simp only [g,no _ _ _ p true,no _ _ _ p false,no _ _ _ pc false,no _ _ _ pr false,
    ite_false,Int.zero_add]
open scoped Classical in
noncomputable def allDiagramsThree (n : Nat) [NeZero n] (b : Times) (l : Block) :=
  (dShapes l.length l l).filter fun ds => decide (anyThree n b l ds)
theorem totalThree (b : Times) (l a c r : Block) (dl : l.Nodup) (pos : ∀ i, 0<b i) (few : (familyFew b n l).length ≤ 3) (p : l.Perm (a++c++r)) (wa : wtPth b a=n) (wc : wtPth b c=n) (wr : wtPth b r=n) (f : DShape → Int) : tot (allDiagramsThree n b l) f = tot (diagramsThree n b l a c r true) f + tot (diagramsThree n b l a c r false) f + tot (diagramsThree n b l c r a false) f + tot (diagramsThree n b l r a c false) f := by
  classical
  simp only [allDiagramsThree,diagramsThree,dTot_filter,decide_eq_true_eq]
  rw [← dTot_add,← dTot_add,← dTot_add]
  apply dTot_congr
  intro ds hd
  exact partitionThree b l a c r dl pos few p wa wc wr ds hd (f ds)
theorem totalWeightThree (b : Times) (l a c r : Block) (dl : l.Nodup) (pos : ∀ i, 0<b i) (few : (familyFew b n l).length ≤ 3) (p : l.Perm (a++c++r)) (wa : wtPth b a=n) (wc : wtPth b c=n) (wr : wtPth b r=n) : tot (allDiagramsThree n b l) dProd = ((l.length:Int)+1)*factorial a.length*factorial c.length*factorial r.length := by
  have pc := rotateTripleFew _ _ _ _ p
  have pr := rotateTripleFew _ _ _ _ pc
  have eq (u v w : Block) (q : l.Perm (u++v++w))
      (mu : wtPth b u=n) (mv : wtPth b v=n) (mw : wtPth b w=n) :
      tot (diagramsThree n b l u v w false) dProd = centralSumFew u v w := by
    rw [(geometricCountThree _ _ _ _ _ false dl pos few q mu mv mw).2,
      centralSumFew,constFew,centralCountFew]
    simp
  have ha : 0<a.length := List.length_pos_iff.mpr (by rintro rfl; exact NeZero.ne n wa.symm)
  have hc : 0<c.length := List.length_pos_iff.mpr (by rintro rfl; exact NeZero.ne n wc.symm)
  have hr : 0<r.length := List.length_pos_iff.mpr (by rintro rfl; exact NeZero.ne n wr.symm)
  rw [totalThree b _ _ _ _ dl pos few p wa wc wr,
    (commonThree _ _ _ _ _ dl pos few p wa wc wr).2,← commonValueFew,
    eq _ _ _ p wa wc wr,eq _ _ _ pc wc wr wa,eq _ _ _ pr wr wa wc]
  have sz := p.length_eq
  rw [List.length_append,List.length_append] at sz
  rw [sz,Int.natCast_add,Int.natCast_add]
  exact tripleValueFew _ _ _ ha hc hr
theorem individualWeightThree (b : Times) (l a c r : Block) (common : Bool) (dl : l.Nodup)
    (pos : ∀ i, 0<b i) (few : (familyFew b n l).length ≤ 3)
    (p : l.Perm (a++c++r)) (wa : wtPth b a=n) (wc : wtPth b c=n) (wr : wtPth b r=n)
    (ds : DShape) (hd : ds∈dShapes l.length l l)
    (g : geometricThree n b l a c r common ds) : dProd ds=if common then 4 else 1 := by
  obtain ⟨_,_,t,h,ht,hh,u,v,w,pu,pv,pw,k⟩ :=
    (basedIffThree b l a c r common dl pos few p wa wc wr ds hd).mpr g
  have wu : wtPth b u=n := (time_weight _ _ _ pu).trans wa
  have wv : wtPth b v=n := (time_weight _ _ _ pv).trans wc
  have ww : wtPth b w=n := (time_weight _ _ _ pw).trans wr
  have nu : u≠[] := by rintro rfl; exact NeZero.ne n wu.symm
  have nv : v≠[] := by rintro rfl; exact NeZero.ne n wv.symm
  have nw : w≠[] := by rintro rfl; exact NeZero.ne n ww.symm
  have q := p.trans ((pu.append pv).append pw).symm
  have du := (List.nodup_append.mp (List.nodup_append.mp (dl.perm q)).1).1
  obtain ⟨j,m,g⟩ := (figMarkThree _ _ _ _ _ _ nu du).mp k
  obtain ⟨hj,eq⟩ := (markThree _ _ _ nu du).mp m
  have link : linkThree ds ([u,v,w],j) := ⟨t,h,ht,hh,u,v,w,rfl,g⟩
  rw [weightThree _ _ _ _ _ dl q nu nv nw hj ds hd link]
  simp only [eq]
end Circle
