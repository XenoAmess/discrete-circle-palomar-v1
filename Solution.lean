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
variable {V : Type} {n : Nat}
def wtPth (b : Nat → Nat) (l : Block) := (l.map b).sum
theorem appendPth (b : Nat → Nat) (u v : Block) :
    wtPth b (u++v) = wtPth b u + wtPth b v := by simp [wtPth]
theorem positivePth (b : Nat → Nat) (pos : ∀ i, 0 < b i) (l : Block) (ne : l ≠ []) :
    0 < wtPth b l := by
  cases l with
  | nil => contradiction
  | cons a l => exact Nat.lt_of_lt_of_le (pos a) (Nat.le_add_right _ _)
def noTriplePth (b : Nat → Nat) (n : Nat) (l : Block) :=
  ∀ u v w : Block, l.Perm (u++v++w) →
    wtPth b u = n → wtPth b v = n → wtPth b w = n → False
theorem pathGainPth [NeZero n] (t h : Nat → V) (b : Nat → Nat) (f : V → Fin n)
    (q : respects t h (fun i => Fin.ofNat n (b i)) f)
    (x y : V) (l : Block) (w : traceWalk t h x l y) :
    f y = f x + Fin.ofNat n (wtPth b l) := by
  rw [propagate _ _ _ _ q _ _ _ w]
  congr 1
  induction l generalizing x with
  | nil => simp [wtPth,gainSum]
  | cons a l ih =>
    rw [traceWalk] at w
    rw [gainSum,ih _ w.2]
    exact Fin.ext (Nat.add_mod _ _ _).symm
theorem closedPth [NeZero n] (t h : Nat → V) (b : Nat → Nat) (f : V → Fin n)
    (q : respects t h (fun i => Fin.ofNat n (b i)) f)
    (pos : ∀ i, 0 < b i) (x : V) (l : Block)
    (ne : l ≠ []) (w : traceWalk t h x l x) : n ≤ wtPth b l := by
  apply cycle_lower b l pos ne (n:=n)
  have e := propagate _ _ _ _ q _ _ _ w
  rw [comm] at e
  exact ((move _ _ _).mp e.symm).trans (ai _)
theorem threePth [NeZero n] (t h : Nat → V) (b : Nat → Nat) (f : V → Fin n)
    (q : respects t h (fun i => Fin.ofNat n (b i)) f)
    (pos : ∀ i, 0 < b i) (l : Block) (mass : wtPth b l = 3*n)
    (no : noTriplePth b n l)
    (x y z : V) (u v w : Block) (p : l.Perm (u++v++w))
    (a : u ≠ []) (c : v ≠ []) (d : w ≠ [])
    (r : traceWalk t h x u x) (s : traceWalk t h y v y)
    (o : traceWalk t h z w z) : False := by
  have e := closedPth _ _ _ _ q pos _ _ a r
  have g := closedPth _ _ _ _ q pos _ _ c s
  have j := closedPth _ _ _ _ q pos _ _ d o
  have k : wtPth b l = wtPth b (u++v++w) := time_weight _ _ _ p
  rw [appendPth,appendPth] at k
  exact no _ _ _ p (by omega) (by omega) (by omega)
theorem oppositePth [NeZero n] (t h : Nat → V) (b : Nat → Nat) (f : V → Fin n)
    (q : respects t h (fun i => Fin.ofNat n (b i)) f)
    (pos : ∀ i, 0 < b i) (l : Block) (mass : wtPth b l = 3*n)
    (no : noTriplePth b n l)
    (x y z : V) (a c d u v w : Block)
    (p : l.Perm ((a++c++d)++(u++v++w)))
    (aa : a ≠ []) (cc : c ≠ []) (dd : d ≠ [])
    (r : traceWalk t h x a y) (s : traceWalk t h y c z) (o : traceWalk t h z d x)
    (rr : traceWalk t h x u z) (ss : traceWalk t h z v y) (oo : traceWalk t h y w x) :
    False := by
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
theorem inversionPth (u v : List V) (a : u.Nodup) (c : v.Nodup)
    (same : ∀ x, x ∈ u ↔ x ∈ v) (ne : u ≠ v) :
    ∃ x y, beforePth x y u ∧ beforePth y x v := by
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
theorem liftMarkPth (t : Nat → V) (p : V → Bool) (l : Block)
    (u v : List V) (x : V) (e : marksPth t p l = u++x::v) :
    ∃ a i w, l = a++i::w ∧ t i=x ∧ marksPth t p a=u ∧ marksPth t p w=v := by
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
theorem splitBeforePth (t h : Nat → V) (p : V → Bool) (x y z : V)
    (i : Nat) (l : Block) (q : traceWalk t h x (i::l) x)
    (r : beforePth y z (marksPth t p l)) :
    ∃ a c d : Block, i::l = a++c++d ∧ a ≠ [] ∧ c ≠ [] ∧ d ≠ [] ∧
      traceWalk t h x a y ∧ traceWalk t h y c z ∧ traceWalk t h z d x := by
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
theorem commonOrderPth [DecidableEq V] [NeZero n]
    (t h : Nat → V) (b : Nat → Nat) (f : V → Fin n)
    (q : respects t h (fun i => Fin.ofNat n (b i)) f)
    (pos : ∀ i, 0 < b i) (l : Block) (mass : wtPth b l = 3*n)
    (no : noTriplePth b n l)
    (x : V) (u v : Block) (perm : l.Perm (u++v))
    (a : u ≠ []) (c : v ≠ []) (du : (u.map t).Nodup) (dv : (v.map t).Nodup)
    (r : traceWalk t h x u x) (s : traceWalk t h x v x) :
    marksPth t (commonPth t u v) u = marksPth t (commonPth t u v) v := by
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
theorem peelPth (t : Nat → V) (p : V → Bool) (l : Block) :
    ∃ a v : Block, l = a++v ∧ marksPth t p a=[] ∧
      (v=[] ∨ ∃ j w, v=j::w ∧ p (t j)=true) := by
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
theorem stepPth (t h : Nat → V) (p : V → Bool) (x y : V) (l : Block)
    (tr : traceWalk t h x l y) (r : freshPth t p l) (z : V) (zs : List V)
    (e : marksPth t p l=z::zs) :
    ∃ a v, l=a++v ∧ legPth t h p x (zs.headD y) a ∧
      traceWalk t h (zs.headD y) v y ∧ freshPth t p v ∧ marksPth t p v=zs := by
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
theorem segmentPth (t h : Nat → V) (p : V → Bool) (x y : V) (u v : Block)
    (r : traceWalk t h x u y) (s : traceWalk t h x v y)
    (fu : freshPth t p u) (fv : freshPth t p v)
    (zs : List V) (eu : marksPth t p u=zs) (ev : marksPth t p v=zs) :
    ∃ ps, leftPth ps=u ∧ rightPth ps=v ∧ chainPth t h p y x ps ∧ ps.length=zs.length := by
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
theorem nonemptyPth (t h : Nat → V) (p : V → Bool) (x y : V) (ps : PairsPth)
    (ch : chainPth t h p y x ps) (d : PairPth) (hd : d ∈ ps) : d.1 ≠ [] ∧ d.2 ≠ [] := by
  induction ps generalizing x with
  | nil => contradiction
  | cons r ps ih =>
    obtain ⟨z,a,c,e⟩ := ch
    rcases List.mem_cons.mp hd with rfl|m
    · exact ⟨a.1,c.1⟩
    exact ih _ e m
theorem congruentPth [NeZero n] (t h : Nat → V) (b : Nat → Nat) (f : V → Fin n)
    (q : respects t h (fun i => Fin.ofNat n (b i)) f) (p : V → Bool)
    (x y : V) (ps : PairsPth) (ch : chainPth t h p y x ps) (d : PairPth) (hd : d ∈ ps) :
    wtPth b d.1 % n = wtPth b d.2 % n := by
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
theorem sizePth (ps : PairsPth) (ne : ∀ d ∈ ps, d.1 ≠ [] ∧ d.2 ≠ []) :
    2*ps.length ≤ (leftPth ps ++ rightPth ps).length := by
  induction ps with
  | nil => simp
  | cons d ps ih =>
    have u := List.length_pos_iff.mpr (ne d (by simp)).1
    have v := List.length_pos_iff.mpr (ne d (by simp)).2
    have k := ih (fun a g => ne a (by simp [g]))
    simp only [List.length_append,leftPth,rightPth,List.flatMap_cons,List.length_cons] at k ⊢
    omega
theorem gapPth {a c : Nat} (ha : a≤n) (hc : 0<c) (e : a%n=c%n) :
    a=c ∨ a+n≤c := by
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
theorem classifyPth (b : Nat → Nat) (ps : PairsPth)
    (pos : ∀ d ∈ ps, 0<wtPth b d.2)
    (con : ∀ d ∈ ps, wtPth b d.1%n=wtPth b d.2%n)
    (lo : wtPth b (leftPth ps)≤n) (hn : 0<n) :
    wtPth b (leftPth ps)≤wtPth b (rightPth ps) ∧
    (wtPth b (leftPth ps)=wtPth b (rightPth ps) → bluePth b ps) ∧
    (wtPth b (leftPth ps)+n=wtPth b (rightPth ps) → redPth b n ps) := by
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
      2*ps.length≤l.length ∧ redPth b n ps := by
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
theorem injectTailPth (t : Nat → V) (l : Block) (d : (l.map t).Nodup)
    (i j : Nat) (hi : i∈l) (hj : j∈l) (e : t i=t j) : i=j := by
  induction l with
  | nil => contradiction
  | cons k l ih =>
    obtain ⟨u,r⟩ := List.nodup_cons.mp d
    rcases List.mem_cons.mp hi with rfl|h <;> rcases List.mem_cons.mp hj with rfl|g
    · rfl
    · exact False.elim (u (List.mem_map.mpr ⟨_,g,e.symm⟩))
    · exact False.elim (u (List.mem_map.mpr ⟨_,h,e⟩))
    exact ih r h g
theorem interiorPth [DecidableEq V] (t : Nat → V) (u v : Block)
    (du : (u.map t).Nodup) (dv : (v.map t).Nodup)
    (i j : Nat) (hi : i∈u++v) (hj : j∈u++v)
    (e : t i=t j) (m : commonPth t u v (t i)≠true) : i=j := by
  rcases List.mem_append.mp hi with r|r <;> rcases List.mem_append.mp hj with s|s
  · exact injectTailPth t u du _ _ r s e
  · exact False.elim (m (decide_eq_true ⟨List.mem_map.mpr ⟨_,r,rfl⟩,
      List.mem_map.mpr ⟨_,s,e.symm⟩⟩))
  · exact False.elim (m (decide_eq_true ⟨List.mem_map.mpr ⟨_,s,e.symm⟩,
      List.mem_map.mpr ⟨_,r,rfl⟩⟩))
  exact injectTailPth t v dv _ _ r s e
theorem traceUniquePth (t h : Nat → V) (p : V → Bool) (l : Block)
    (uniq : ∀ i j, i∈l → j∈l → t i=t j → p (t i)≠true → i=j)
    (a c : Block) (x y z : V) (r : traceWalk t h x a y) (s : traceWalk t h x c z)
    (ea : marksPth t p a=[]) (ec : marksPth t p c=[])
    (ha : a ⊆ l) (hc : c ⊆ l) (my : p y=true) (mz : p z=true) :
    a=c ∧ y=z := by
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
theorem legUniquePth [DecidableEq V] (t h : Nat → V) (u v : Block)
    (du : (u.map t).Nodup) (dv : (v.map t).Nodup)
    (i : Nat) (a c : Block) (x y z : V)
    (r : legPth t h (commonPth t u v) x y (i::a))
    (s : legPth t h (commonPth t u v) x z (i::c))
    (ha : i::a ⊆ u++v) (hc : i::c ⊆ u++v)
    (my : commonPth t u v y=true) (mz : commonPth t u v z=true) :
    a=c ∧ y=z := by
  exact traceUniquePth _ _ _ _ (interiorPth t u v du dv) _ _ (h i) y z
    (show x=t i ∧ _ from r.2.1).2 (show x=t i ∧ _ from s.2.1).2 r.2.2.2 s.2.2.2
    (fun _ g => ha (by simp [g])) (fun _ g => hc (by simp [g])) my mz
variable {α β : Type}
theorem flatSizePth (xs : List α) (f : α → List β) (k : Nat)
    (q : ∀ i∈xs, (f i).length=k) : (xs.flatMap f).length=xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,q _ (by simp),ih (fun i h => q _ (by simp [h])),
      List.length_cons,Nat.succ_mul,Nat.add_comm]
theorem injMapPth (xs : List α) (f : α → β) (e : ∀ i j, f i=f j → i=j)
    (d : xs.Nodup) : (xs.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun {i j} h q => h (e i j q)) d
theorem flatUniquePth (xs : List α) (f : α → List β) (d : xs.Nodup)
    (r : ∀ x∈xs, (f x).Nodup)
    (u : ∀ i j z, z∈f i → z∈f j → i=j) : (xs.flatMap f).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨r,List.Pairwise.imp ?_ d⟩
  intro i j h a g b k e
  subst b
  exact h (u _ _ _ g k)
def ordersPth : Nat → Block → Blocks
  | 0, _ => [[]]
  | k+1, xs => xs.flatMap fun i => (ordersPth k (xs.erase i)).map (i :: ·)
theorem orderCountPth (k : Nat) (xs : Block) (sz : xs.length=k) :
    (ordersPth k xs).length=factorial k := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    rw [ordersPth,flatSizePth _ _ (factorial k),sz,factorial]
    intro i hi
    rw [List.length_map,ih _ (by rw [List.length_erase_of_mem hi,sz]; simp)]
theorem orderMemPth (k : Nat) (xs ys : Block) (sz : xs.length=k) :
    ys∈ordersPth k xs ↔ ys.Perm xs := by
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
theorem orderUniquePth (k : Nat) (xs : Block) (d : xs.Nodup) :
    (ordersPth k xs).Nodup := by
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
theorem wordsMemPth (xs ys : Blocks) :
    ys∈wordsPth xs ↔ sameBlocksPth ys xs := by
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
theorem codeCountPth (r : PairPth) (ps : PairsPth) :
    (codesPth r ps).length=factorial ps.length * weightPth (blocksPth r ps) := by
  rw [codesPth,flatSizePth _ _ (weightPth (blocksPth r ps)),orderCountPth _ _ (by simp)]
  intro i _
  rw [List.length_map,wordsCountPth]
theorem codeMemPth (r : PairPth) (ps : PairsPth) (v : Block) (w : Blocks) :
    v::w ∈ codesPth r ps ↔ v.Perm (List.range ps.length) ∧
      sameBlocksPth w (blocksPth r ps) := by
  simp [codesPth,wordsMemPth,orderMemPth]
theorem codeUniquePth (r : PairPth) (ps : PairsPth)
    (d : (blocksPth r ps).flatten.Nodup) : (codesPth r ps).Nodup := by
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
theorem codeSignedPth (r : PairPth) (ps : PairsPth) :
    tot (codesPth r ps) (fun _ => (-1:Int)^(ps.length+1)) =
    (-1:Int)^(ps.length+1) * factorial ps.length * weightPth (blocksPth r ps) := by
  have k (ys : List Blocks) (c : Int) : tot ys (fun _ => c) = c * ys.length := by
    induction ys with
    | nil => simp
    | cons i ys ih => rw [tc,ih,List.length_cons,Int.natCast_add,Int.natCast_one,Int.mul_add,
        Int.mul_one,Int.add_comm]
  rw [k,codeCountPth,Int.natCast_mul,Int.mul_assoc]
theorem extPth (u v : Block) (du : u.Nodup) (dv : v.Nodup)
    (q : ∀ x, x∈u ↔ x∈v) : u.Perm v := by
  apply List.perm_iff_count.mpr
  intro i
  rw [du.count,dv.count]
  simp [q]
def insidePth (l a : Block) := l.filter fun i => decide (i∈a)
def outsidePth (l a : Block) := l.filter fun i => !decide (i∈a)
theorem splitPth (l a : Block) (dl : l.Nodup) (da : a.Nodup) (ha : a ⊆ l) :
    l.Perm (a++outsidePth l a) := by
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
theorem crossBlocksPth (l a c : Block) (dl : l.Nodup) (da : a.Nodup) (dc : c.Nodup)
    (ha : a ⊆ l) (hc : c ⊆ l) :
    l.Perm (insidePth a c ++ outsidePth a c ++ outsidePth c a ++ outsidePth l (a++c)) ∧
    (insidePth a c ++ outsidePth a c).Perm a ∧
    (insidePth a c ++ outsidePth c a).Perm c := by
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
theorem crossingPth (b : Nat → Nat) (pos : ∀ i, 0<b i) (l : Block) (dl : l.Nodup)
    (mass : wtPth b l=3*n) (no : noTriplePth b n l)
    (a c : Block) (da : a.Nodup) (dc : c.Nodup)
    (ha : a ⊆ l) (hc : c ⊆ l) (wa : wtPth b a=n) (wc : wtPth b c=n)
    (ne : ¬a.Perm c) :
    validCrossPth b n l (insidePth a c) (outsidePth a c) (outsidePth c a)
      (outsidePth l (a++c)) := by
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
theorem crossInversePth (b : Nat → Nat) (l r u v s : Block) (dl : l.Nodup)
    (mass : wtPth b l=3*n) (cross : validCrossPth b n l r u v s) :
    wtPth b (r++u)=n ∧ wtPth b (r++v)=n ∧ ¬(r++u).Perm (r++v) ∧
    (insidePth (r++u) (r++v)).Perm r ∧ (outsidePth (r++u) (r++v)).Perm u ∧
    (outsidePth (r++v) (r++u)).Perm v ∧ (outsidePth l ((r++u)++(r++v))).Perm s := by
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
theorem crossTermPth (l a c : Block) :
    tot (codesPth (insidePth a c, outsidePth l (a++c))
      [(outsidePth a c, outsidePth c a)]) (fun _ => (-1:Int)^2) =
    (factorial (insidePth a c).length : Int) * factorial (outsidePth a c).length *
      factorial (outsidePth c a).length * factorial (outsidePth l (a++c)).length := by
  refine (codeSignedPth (insidePth a c, outsidePth l (a++c)) [(outsidePth a c, outsidePth c a)]).trans ?_
  simp [weightPth,blocksPth,factorial]
  ac_rfl
def bothPth : PairsPth → Block
  | [] => []
  | (u,v)::ps => u++(v++bothPth ps)
theorem blueMassPth (b : Nat → Nat) (ps : PairsPth) (eq : bluePth b ps) :
    wtPth b (bothPth ps)=2*wtPth b (leftPth ps) := by
  induction ps with
  | nil => rfl
  | cons d ps ih =>
    have e := eq d (by simp)
    change wtPth b (d.1++(d.2++bothPth ps))=2*wtPth b (d.1++leftPth ps)
    rw [appendPth,appendPth,appendPth,ih (fun i h => eq _ (by simp [h]))]
    omega
theorem branchBoundPth (b : Nat → Nat) (n : Nat) (r : Block) (ps : PairsPth)
    (d : (r++bothPth ps).Nodup) (eq : bluePth b ps)
    (ne : ∀ a∈ps, a.1≠[]) (mass : wtPth b r + wtPth b (leftPth ps)=n)
    (F : Blocks) (all : ∀ a : Block, a.Nodup → r ⊆ a → a ⊆ r++bothPth ps →
      wtPth b a=n → ∃ c ∈ F, a.Perm c) :
    2^ps.length ≤ F.length := by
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
theorem orderBoundPth (b : Nat → Nat) (l r s : Block) (ps : PairsPth)
    (dl : l.Nodup) (mass : wtPth b l=3*n)
    (q : l.Perm (s++(r++bothPth ps))) (red : wtPth b s=wtPth b r+n)
    (blue : bluePth b ps) (ne : ∀ a∈ps, a.1≠[]) (F : Blocks)
    (all : ∀ a : Block, a.Nodup → a ⊆ l → wtPth b a=n → ∃ c∈F, a.Perm c) :
    2^ps.length ≤ F.length := by
  have e : wtPth b (s++(r++bothPth ps))=wtPth b l := time_weight _ _ _ q.symm
  rw [appendPth,appendPth,blueMassPth _ _ blue] at e
  apply branchBoundPth b n r ps (List.nodup_append.mp (dl.perm q)).2.1 blue ne (by omega)
  intro a da _ ha wa
  exact all a da (fun x h => q.mem_iff.mpr (List.mem_append.mpr (Or.inr (ha h)))) wa
abbrev SitePth (n : Nat) := Fin n × Nat
def sameOnPth (l : Block) (t h u v : Nat → V) :=
  ∀ i∈l, u i=t i ∧ v i=h i
theorem keepTracePth (l : Block) (t h u v : Nat → V) (x y : V)
    (q : traceWalk t h x l y) (same : sameOnPth l t h u v) : traceWalk u v x l y := by
  induction l generalizing x with
  | nil => exact q
  | cons i l ih =>
    obtain ⟨a,c⟩ := same i (by simp)
    rw [traceWalk] at q ⊢
    rw [a,c]
    exact ⟨q.1,ih _ q.2 (fun j h => same _ (by simp [h]))⟩
theorem drawLegPth [NeZero n] (b : Nat → Nat) (l : Block)
    (dl : l.Nodup) (ne : l≠[]) (x y : SitePth n) (e : y.1=x.1+Fin.ofNat n (wtPth b l))
    (t h : Nat → SitePth n)
    (q : respects t h (fun i => Fin.ofNat n (b i)) Prod.fst) :
    ∃ u v : Nat → SitePth n, respects u v (fun i => Fin.ofNat n (b i)) Prod.fst ∧
      (∀ i, i∉l → u i=t i ∧ v i=h i) ∧ traceWalk u v x l y ∧
      ∀ i∈l.tail, (u i).2=i := by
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
theorem keepDrawPth (ps : PairsPth) (t h u v : Nat → SitePth n)
    (x y : SitePth n) (q : drawnPth t h y x ps) (same : sameOnPth (bothPth ps) t h u v) :
    drawnPth u v y x ps := by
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
theorem drawChainPth [NeZero n] (b : Nat → Nat) (ps : PairsPth)
    (d : (bothPth ps).Nodup) (ne : ∀ a∈ps, a.1≠[] ∧ a.2≠[])
    (con : ∀ a∈ps, wtPth b a.1%n=wtPth b a.2%n)
    (y : SitePth n) (p : Fin n) (e : y.1=p+Fin.ofNat n (wtPth b (leftPth ps))) :
    ∃ t h : Nat → SitePth n, respects t h (fun i => Fin.ofNat n (b i)) Prod.fst ∧
      drawnPth t h y (basePth ps y p) ps := by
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
theorem bothPermPth (ps : PairsPth) :
    (bothPth ps).Perm (leftPth ps++rightPth ps) := by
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
theorem drawnTracePth (t h : Nat → SitePth n) (ps : PairsPth) (x y : SitePth n)
    (g : drawnPth t h y x ps) :
    traceWalk t h x (leftPth ps) y ∧ traceWalk t h x (rightPth ps) y := by
  induction ps generalizing x with
  | nil => exact ⟨g,g⟩
  | cons a ps ih =>
    obtain ⟨z,u,v,_,_,w⟩ := g
    obtain ⟨r,s⟩ := ih _ w
    exact ⟨(trace_join _ _ _ _ a.1 (leftPth ps)).mpr ⟨z,u,r⟩,
      (trace_join _ _ _ _ a.2 (rightPth ps)).mpr ⟨z,v,s⟩⟩
theorem rebuildPth [NeZero n] (b : Nat → Nat) (a c : Block) (ps : PairsPth)
    (d : (bothPth ((a,c)::ps)).Nodup)
    (mass : wtPth b (bothPth ((a,c)::ps))=3*n)
    (ne : ∀ u∈(a,c)::ps, u.1≠[] ∧ u.2≠[])
    (red : wtPth b c=wtPth b a+n) (blue : bluePth b ps) :
    ∃ t h : Nat → SitePth n, ∃ x : SitePth n,
      respects t h (fun i => Fin.ofNat n (b i)) Prod.fst ∧
      drawnPth t h x x ((a,c)::ps) ∧ balanced t h (bothPth ((a,c)::ps)) ∧
      traceWalk t h x (leftPth ((a,c)::ps)++rightPth ((a,c)::ps)) x := by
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
theorem orderOnePth (a c : Block) :
    tot (codesPth (a,c) []) (fun _ => (-1:Int)^1) =
    -((factorial a.length : Int) * factorial c.length) := by
  refine (codeSignedPth (a,c) []).trans ?_
  simp [weightPth,blocksPth,factorial]
def cycPth (a : Nat) := factorial (a-1)
theorem slackCyclePth (a : Nat) (ha : 0<a) : cycPth a*a=factorial a := by
  cases a with
  | zero => contradiction
  | succ a => rw [cycPth,Nat.succ_sub_one,factorial,Nat.mul_comm]
theorem splitSlackPth (a c : Nat) (ha : 0<a) (hc : 0<c) :
    cycPth a * (cycPth c*c) = cycPth a * cycPth (c+1) ∧
    cycPth a * (cycPth c*c) * (a*c+a) = factorial a * factorial (c+1) := by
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
theorem baseSlackPth (n r : Nat) (hr : 0<r) (splits : List (Nat × Nat))
    (pos : ∀ p∈splits, 0<p.1 ∧ 0<p.2) :
    (factorial r:Int) + tot splits (splitBasePth n) =
    (cycPth r*r : Nat) + tot splits (splitMainPth n) - tot splits splitLossPth := by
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
theorem simpleMassPth [NeZero n] (t h : Nat → V) (b : Nat → Nat)
    (f : V → Fin n) (q : respects t h (fun i => Fin.ofNat n (b i)) f)
    (pos : ∀ i, 0<b i) (u : Block) (a : simplePth t h u) :
    n≤wtPth b u ∧ (wtPth b u=n ∨ 2*n≤wtPth b u) := by
  obtain ⟨ne,_,x,r⟩ := a
  have e := closedPth _ _ _ _ q pos _ _ ne r
  have k := propagate _ _ _ _ q _ _ _ r
  rw [comm] at k
  have g := (cycle_mod b u (n:=n)).mp (((move _ _ _).mp k.symm).trans (ai _))
  have d := gapPth (Nat.le_refl n) (positivePth b pos u ne)
    ((Nat.mod_self n).trans (Nat.dvd_iff_mod_eq_zero.mp g).symm)
  exact ⟨e,by omega⟩
theorem cycleShapePth [NeZero n] (t h : Nat → V) (b : Nat → Nat)
    (f : V → Fin n) (q : respects t h (fun i => Fin.ofNat n (b i)) f)
    (pos : ∀ i, 0<b i) (l : Block) (mass : wtPth b l=3*n)
    (no : noTriplePth b n l) (ws : Blocks) (perm : l.Perm ws.flatten)
    (cy : cycleList t h ws) :
    (∃ u, l.Perm u ∧ simplePth t h u) ∨
    ∃ u v, l.Perm (u++v) ∧ simplePth t h u ∧ simplePth t h v ∧
      wtPth b u=n ∧ wtPth b v=2*n := by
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
theorem cycleHeadPth (t h : Nat → V) (u : Block) (a : simplePth t h u)
    (i : Nat) (hi : i∈u) : h i∈u.map t := by
  obtain ⟨_,_,x,w⟩ := a
  rcases head_seen _ _ _ _ w i hi with g|m
  · cases u with
    | nil => contradiction
    | cons j u =>
      have q : x=t j := (show x=t j ∧ _ from w).1
      simp [g,q]
  exact List.mem_map.mpr m
theorem meetingPth (t h : Nat → V) (l : Block) (conn : joined t h l)
    (u v : Block) (p : l.Perm (u++v)) (a : simplePth t h u) (c : simplePth t h v) :
    ∃ x, x∈u.map t ∧ x∈v.map t := by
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
theorem rotatePth (t h : Nat → V) (u : Block) (a : simplePth t h u)
    (x : V) (g : x∈u.map t) :
    ∃ v, u.Perm v ∧ (v.map t).Nodup ∧ traceWalk t h x v x := by
  obtain ⟨_,d,y,w⟩ := a
  obtain ⟨r,s,e,p,q⟩ := split_seen t h y x u w (Or.inr (List.mem_map.mp g))
  subst u
  have perm : (r++s).Perm (s++r) := List.perm_append_comm
  exact ⟨_,perm,d.perm (perm.map t),(trace_join _ _ _ _ _ _).mpr ⟨y,q,p⟩⟩
theorem connectedPth [DecidableEq V] [NeZero n] (t h : Nat → V) (b : Nat → Nat)
    (f : V → Fin n) (q : respects t h (fun i => Fin.ofNat n (b i)) f)
    (pos : ∀ i, 0<b i) (l : Block) (mass : wtPth b l=3*n)
    (no : noTriplePth b n l) (bal : balanced t h l) (conn : joined t h l) :
    (∃ u, l.Perm u ∧ simplePth t h u) ∨
    ∃ x ps, l.Perm (leftPth ps++rightPth ps) ∧
      ((leftPth ps).map t).Nodup ∧ ((rightPth ps).map t).Nodup ∧
      chainPth t h (commonPth t (leftPth ps) (rightPth ps)) x x ps ∧
      ps.length=(marksPth t (commonPth t (leftPth ps) (rightPth ps)) (leftPth ps)).length ∧
      2*ps.length≤l.length ∧ redPth b n ps := by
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
theorem complementPth [NeZero n] (t h : Nat → V) (b : Nat → Nat)
    (f : V → Fin n) (q : respects t h (fun i => Fin.ofNat n (b i)) f)
    (pos : ∀ i, 0<b i) (l a c : Block) (mass : wtPth b l=3*n)
    (no : noTriplePth b n l) (split : l.Perm (a++c)) (wa : wtPth b a=n)
    (bal : balanced t h c) (conn : joined t h c) :
    ∃ u, c.Perm u ∧ simplePth t h u := by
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
theorem powerPth (b : Nat → Nat) (l : Block) (ps : PairsPth)
    (dl : l.Nodup) (mass : wtPth b l=3*n)
    (q : l.Perm (leftPth ps++rightPth ps)) (red : redPth b n ps)
    (ne : ∀ a∈ps, a.1≠[]) (F : Blocks)
    (all : ∀ a : Block, a.Nodup → a ⊆ l → wtPth b a=n → ∃ c∈F, a.Perm c) :
    2^(ps.length-1) ≤ F.length := by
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
theorem sumCodesPth (n : Nat) (l : Block) (F : PairsPth)
    (higher : List (PairPth × PairsPth)) :
    (cycPth l.length:Int) + tot F (splitTermPth n) + tot F (fun a => signedWordsPth a []) +
      tot higher (fun d => signedWordsPth d.1 d.2) =
    basicPth n l F + tot higher (fun d => (-1:Int)^(d.2.length+1) * factorial d.2.length *
      weightPth (blocksPth d.1 d.2)) := by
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
