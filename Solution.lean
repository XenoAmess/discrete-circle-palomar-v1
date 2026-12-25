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
theorem bal_rot (as : List (Fin n)) (f : Profile n) (t : Fin n) :
    Bal as (rot t f) = Bal as f := by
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
theorem bal_zero (as : List (Fin n)) (f : Profile n) (x : Fin n)
    (h : (as.length:Int) < f x) : Bal as f = 0 := by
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
theorem step_comm (f : Profile n) (a b s t : Fin n) :
    stepD (stepD f a s) b t = stepD (stepD f b t) a s := by
  funext x
  unfold stepD
  omega
def diffB (as : List (Fin n)) (f : Profile n) (a : Fin n) :=
  Bal as (stepD f a (inv a)) - Bal as (stepD f a 0)
theorem bal_strip (a : Fin n) (as : List (Fin n)) (f : Profile n) :
    f 0 * Bal (a::as) f =
    diffB as f a + S (fun s => stepD f a s 0 * Bal as (stepD f a s)) := by
  have e (s : Fin n) : hit (s+a) 0 = hit s (inv a) := by
    simp only [hit,move,Fin.zero_add]
  have z (s : Fin n) : stepD f a s 0 = f 0 + (hit s 0 - hit s (inv a)) := by
    rw [stepD,e]
  simp only [z,Int.add_mul,Int.sub_mul,sadd,smul,ssub,pick,Bal,diffB]
  omega
theorem diff_sum (as : List (Fin n)) (f : Profile n) (a b : Fin n) :
    S (fun s => diffB as (stepD f a s) b) = diffB (a::as) f b := by
  simp only [diffB,step_comm f a,ssub,Bal]
theorem con_one (f : Profile n) (a : Fin n) :
    f 0 * Bal [a] f = diffB [] f a := by
  rw [bal_strip]
  have e (s : Fin n) : stepD f a s 0 * Bal [] (stepD f a s) = 0 := by
    rw [bal_nil]
    split
    · rename_i e
      rw [e,Int.zero_mul]
    · rw [Int.mul_zero]
  simp only [e,scon,Int.mul_zero,Int.add_zero]
theorem con_two (f : Profile n) (a b : Fin n) :
    f 0 * Bal [a,b] f =
    diffB [b] f a + diffB [a] f b := by
  rw [bal_strip]
  simp only [con_one,diff_sum]
theorem con_three (f : Profile n) (a b c : Fin n) :
    f 0 * Bal [a,b,c] f =
    diffB [b,c] f a + diffB [a,c] f b + diffB [a,b] f c := by
  rw [bal_strip]
  simp only [con_two,sadd,diff_sum,Int.add_assoc]
theorem con_four (f : Profile n) (a b c d : Fin n) :
    f 0 * Bal [a,b,c,d] f =
    diffB [b,c,d] f a + diffB [a,c,d] f b + diffB [a,b,d] f c + diffB [a,b,c] f d := by
  rw [bal_strip]
  simp only [con_three,sadd,diff_sum,Int.add_assoc]
theorem inv_ne {a : Fin n} (ha : a ≠ 0) : inv a ≠ 0 := by
  intro h
  have := ai a
  rw [h,Fin.add_zero] at this
  contradiction
theorem bal_in (as : List (Fin n)) (a b : Fin n) :
    Bal as (stepD (dif 0 a) b (inv b)) = Bal as (dif 0 (a+b)) := by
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
theorem bal_one (x y e : Fin n) (he : e ≠ 0) (eq : y+e=x) :
    Bal [e] (dif x y) = 1 := by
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
theorem out_lower (a b : Fin n) (ha : a ≠ 0) (hb : b ≠ 0) :
    stepD (dif 0 a) b 0 0 = 2 := by simp [stepD,dif,hit,ha,hb]
theorem bal_three (a b c : Fin n) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (eq : a+b+c=0) : Bal [b,c] (dif 0 a) = 2 := by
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
theorem square_yes (a b c d e : Fin n) (s : a+b+c+d+e=0)
    (h : a+c=0 ∨ a+d=0 ∨ b+c=0 ∨ b+d=0) :
    ∃ x y, squareD a b c d = dif x y ∧ y+e=x := by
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
theorem square_no (a b c d : Fin n) (h : ¬(a+c=0 ∨ a+d=0 ∨ b+c=0 ∨ b+d=0)) :
    0 < squareD a b c d (inv c) ∧ 0 < squareD a b c d (inv d) ∧
    (inv c=inv d → squareD a b c d (inv c)=2) := by
  simp only [oppositeD,not_or] at h
  simp only [squareD,hit,h.1,h.2.1,h.2.2.1,h.2.2.2,ite_false,ite_true]
  grind
theorem square_nil (a b c d : Fin n) (s : a+b+c+d=0) :
    Bal [] (squareD a b c d) = meetsD a b c d := by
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
theorem square_one (a b c d e : Fin n) (he : e ≠ 0) (s : a+b+c+d+e=0) :
    Bal [e] (squareD a b c d) = meetsD a b c d := by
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
theorem two_in (a b c d : Fin n) :
    stepD (stepD (stepD (dif 0 a) b 0) c (inv c)) d (inv d) = squareD a b c d := by
  funext v
  simp only [stepD,dif,squareD,Fin.zero_add,comm (inv c) c,comm (inv d) d,ai]
  omega
theorem sub_nilD (x y : Int) : y=0 → x-y=x := by omega
theorem diff_in (as : List (Fin n)) (a b c d : Fin n)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (l : as.length ≤ 1) :
    diffB as (stepD (stepD (dif 0 a) b 0) c (inv c)) d = Bal as (squareD a b c d) := by
  rw [diffB,two_in]
  apply sub_nilD
  apply bal_zero _ _ 0
  simp only [stepD,dif,Fin.zero_add,comm (inv c) c,ai,hit,ha,hb,hd,inv_ne hc,ite_false,ite_true]
  omega
theorem two_out (as : List (Fin n)) (a b c : Fin n)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (l : as.length ≤ 2) :
    diffB as (stepD (dif 0 a) b 0) c = Bal as (stepD (stepD (dif 0 a) b 0) c (inv c)) := by
  rw [diffB]
  apply sub_nilD
  apply bal_zero _ _ 0
  simp only [stepD,dif,Fin.zero_add,hit,ha,hb,hc,ite_false,ite_true]
  omega
theorem fork_pos (a b c : Fin n) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    stepD (stepD (dif 0 a) b 0) c (inv c) 0 = 1 := by
  simp [stepD,dif,hit,ha,hb,inv_ne hc,comm (inv c) c]
theorem meet_sym (a b c d : Fin n) : meetsD a b c d = meetsD a b d c := by
  unfold meetsD
  grind
theorem fork_four (a b c d : Fin n) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (s : a+b+c+d=0) :
    Bal [c,d] (stepD (dif 0 a) b 0) = meetsD a b c d := by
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
theorem fork_five (a b c d e : Fin n) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (he : e ≠ 0) (s : a+b+c+d+e=0) :
    Bal [c,d,e] (stepD (dif 0 a) b 0) = meetsD a b c d + meetsD a b c e + meetsD a b d e := by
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
theorem meet_four (a b c d : Fin n) (s : a+b+c+d=0) :
    meetsD a b c d = opp b c + opp b d - opp b c * opp b d := by
  have p := balancing_pair a c b d (by simpa only [assoc,comm,switch_fin] using s)
  have q := balancing_pair a d b c (by simpa only [assoc,comm,switch_fin] using s)
  unfold meetsD opp
  simp only [p,q]
  grind
theorem bal_flat (b : Fin n) (bs : List (Fin n)) :
    Bal (b::bs) (dif 0 0) = n * Bal bs (dif 0 b) := by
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
theorem glue_four (a b c d : Fin n) (hc : c ≠ 0) (hd : d ≠ 0) (s : a+b+c+d=0) :
    Bal [c,d] (dif 0 (a+b)) = 2 + ((n:Int)-2) * opp c d := by
  by_cases h : a+b=0
  · have p := (balancing_pair _ _ _ _ s).mp h
    rw [h,bal_flat,bal_one _ _ _ hd p,opp,ite_eq_left p]
    omega
  · have p : c+d ≠ 0 := mt (balancing_pair _ _ _ _ s).mpr h
    rw [bal_three _ _ _ h hc hd s]
    simp [opp,p]
def Q4 (n : Nat) (x y z : Int) := 6 + ((n:Int)-4)*(x+y+z) + x*y + x*z + y*z
theorem bal_four (a b c d : Fin n) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (s : a+b+c+d=0) :
    Bal [b,c,d] (dif 0 a) = Q4 n (opp b c) (opp b d) (opp c d) := by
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
theorem disjointD (a b c d e : Fin n) (he : e ≠ 0) (s : a+b+c+d+e=0) :
    a+b=0 → c+d≠0 := by
  intro h q
  rw [assoc (a+b) c d,h,q,Fin.zero_add,Fin.zero_add] at s
  contradiction
theorem opp_disjoint (a b c d e : Fin n) (he : e ≠ 0) (s : a+b+c+d+e=0) :
    opp a b * opp c d = 0 := by
  have p := disjointD a b c d e he s
  unfold opp
  grind
def Qcross (x y z w : Int) := x+y+z+w - x*y - x*z - y*w - z*w
theorem meet_five (a b c d e : Fin n) (he : e ≠ 0) (s : a+b+c+d+e=0) :
    meetsD a b c d = Qcross (opp a c) (opp a d) (opp b c) (opp b d) := by
  have p := disjointD a c b d e he (by simpa only [assoc,comm,switch_fin] using s)
  have q := disjointD a d b c e he (by simpa only [assoc,comm,switch_fin] using s)
  unfold Qcross meetsD opp
  grind
theorem glue_five (a b c d e : Fin n) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (s : a+b+c+d+e=0) :
    Bal [c,d,e] (dif 0 (a+b)) =
      (2*(n:Int)-6)*opp a b + Q4 n (opp c d) (opp c e) (opp d e) := by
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
      scoreD n (ab+ac+ad+ae+bc+bd+be+cd+ce+de) := by
  unfold Qbranch Q4 Qcross scoreD
  grind
theorem branch_five (a b c d e : Fin n) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (s : a+b+c+d+e=0) :
    diffB [c,d,e] (dif 0 a) b = Qbranch n (opp a b) (opp c d) (opp c e) (opp d e)
      (opp a c) (opp a d) (opp a e) (opp b c) (opp b d) (opp b e) := by
  rw [diffB,bal_in,glue_five _ _ _ _ _ hc hd he s,fork_five _ _ _ _ _ ha hb hc hd he s,
    meet_five _ _ _ _ _ he s,meet_five _ _ _ _ _ hd (by simpa only [assoc,comm,switch_fin] using s),
    meet_five _ _ _ _ _ hc (by simpa only [assoc,comm,switch_fin] using s)]
  rfl
def P5 (a b c d e : Fin n) :=
  opp a b+opp a c+opp a d+opp a e+opp b c+opp b d+opp b e+opp c d+opp c e+opp d e
set_option maxHeartbeats 2000000 in
theorem bal_five (a b c d e : Fin n) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (s : a+b+c+d+e=0) :
    Bal [b,c,d,e] (dif 0 a) = scoreD n (P5 a b c d e) := by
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
theorem flat_count (f : Profile n) (m : S f = 2*(n:Int)) :
    exactTwo f = Bal [] (D f) := by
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
theorem cover_balance (as : List Nat) (f : Profile n)
    (m : S f + (as.sum:Int) = 2*(n:Int)+1) :
    placements as f = Bal (as.map (Fin.ofNat n) ++ [Fin.ofNat n (n-1)]) (D f) := by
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
theorem mod_addD (a b : Nat) :
    Fin.ofNat n a + Fin.ofNat n b = Fin.ofNat n (a+b) := by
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
theorem four_count (n : Nat) [NeZero n] (a b c d : Nat)
    (ha : 0<a ∧ a<n) (hb : 0<b ∧ b<n) (hc : 0<c ∧ c<n) (hd : 0<d ∧ d<n)
    (s : a+b+c+d=2*n+1) :
    placements [b,c,d] (arc (0:Fin n) a) = score n (pairs n a b c d) := by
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
theorem four_witness (n : Nat) [NeZero n] :
    placements [2,2,2] (arc (0 : Fin 3) 1) = 12 ∧
    placements [2,3,4] (arc (0 : Fin 5) 2) = 22 ∧
    placements [3,3,5] (arc (0 : Fin 6) 2) = 24 ∧
    (4≤n → placements [2,n-1,n-1] (arc (0:Fin n) 1) = 6*(n:Int)-6) ∧
    (7≤n → placements [3,n-4,n-1] (arc (0:Fin n) 3) = 24) := by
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
theorem balance_moves (t : Nat) (h : 3 ≤ t) [NeZero (2*t)] :
    placements [t,t,t+2] (arc (0:Fin (2*t)) (t-1)) <
      placements [t-1,t+1,t+2] (arc (0:Fin (2*t)) (t-1)) ∧
    placements [t,t+1,t+1] (arc (0:Fin (2*t)) (t-1)) <
      placements [t,t,t+1] (arc (0:Fin (2*t)) t) := by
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
    p i < n ↔ i < n := by
  constructor
  · intro hi
    by_cases g : n ≤ i
    · rw [h.1 i g] at hi
      omega
    · omega
  · intro hi
    by_cases g : n ≤ p i
    · have := h.2.1 _ _ (h.1 _ g)
      omega
    · omega
theorem swap_twiceDrp (n i j : Nat) : swapDrp n i (swapDrp n i j) = j := by
  unfold swapDrp
  repeat split <;> try omega
theorem swap_bijDrp {m n : Nat} {p : Times} (h : permDrp m p) (i : Nat) :
    (∀ a b, insDrp n p i a = insDrp n p i b → a = b) ∧
    (∀ j, ∃ k, insDrp n p i k = j) := by
  constructor
  · intro a b e
    have u := congrArg (swapDrp n i) (h.2.1 (swapDrp n i a) (swapDrp n i b) e)
    simpa only [swap_twiceDrp] using u
  · intro j
    obtain ⟨k,e⟩ := h.2.2 j
    exact ⟨swapDrp n i k,by simp only [insDrp,swap_twiceDrp,e]⟩
theorem ins_permDrp {n : Nat} {p : Times} (h : permDrp n p) (i : Nat) (hi : i ≤ n) :
    permDrp (n+1) (insDrp n p i) := by
  refine ⟨?_,swap_bijDrp h i⟩
  intro j hj
  simp only [insDrp,swapDrp,ite_eq_right (show j ≠ n by omega),ite_eq_right (show j ≠ i by omega)]
  exact h.1 j (by omega)
theorem perms_iffDrp (n : Nat) (p : Times) : p ∈ permsDrp n ↔ permDrp n p := by
  induction n generalizing p with
  | zero =>
    simp only [permsDrp,List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨fun _ _ => rfl,fun _ _ h => h,fun j => ⟨j,rfl⟩⟩
    · exact fun h => funext fun i => h.1 i (Nat.zero_le _)
  | succ n ih =>
    simp only [permsDrp,List.mem_flatMap,List.mem_map,List.mem_range,ih]
    constructor
    · rintro ⟨q,h,i,hi,rfl⟩
      exact ins_permDrp h i (by omega)
    · intro h
      obtain ⟨i,e⟩ := h.2.2 n
      have hi := (rangeDrp h i).mp (by omega)
      refine ⟨insDrp n p i,⟨?_,swap_bijDrp h i⟩,i,hi,?_⟩
      · intro j hj
        by_cases u : j = n
        · simp [insDrp,swapDrp,u,e]
        · simp only [insDrp,swapDrp,ite_eq_right u,ite_eq_right (show j ≠ i by omega)]
          exact h.1 j (by omega)
      · funext j
        simp only [insDrp,swap_twiceDrp]
theorem listDrp {n : Nat} {p : Times} (h : permDrp n p) :
    ((List.range n).map p).Perm (List.range n) := by
  have nd : ((List.range n).map p).Nodup :=
    List.nodup_range.map p (fun i j e u => e (h.2.1 _ _ u))
  apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
  intro j
  simp only [List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,t,rfl⟩
    exact (rangeDrp h i).mpr t
  · intro hj
    obtain ⟨i,rfl⟩ := h.2.2 j
    exact ⟨i,(rangeDrp h i).mp hj,rfl⟩
theorem ins_injDrp {n i j : Nat} {p q : Times} (h : permDrp n p) (g : permDrp n q)
    (e : insDrp n p i = insDrp n q j) : p = q ∧ i = j := by
  have u : insDrp n p i i = n := by simp [insDrp,swapDrp]; split <;> simp_all [h.1]
  have v : insDrp n q j j = n := by simp [insDrp,swapDrp]; split <;> simp_all [g.1]
  rw [e] at u
  have t := (swap_bijDrp (n:=n) g j).1 i j (u.trans v.symm)
  subst j
  refine ⟨?_,rfl⟩
  funext a
  simpa only [insDrp,swap_twiceDrp] using congrFun e (swapDrp n i a)
theorem nodupDrp (n : Nat) : (permsDrp n).Nodup := by
  induction n with
  | zero => simp [permsDrp]
  | succ n ih =>
    rw [permsDrp]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro p hp
      have h := (perms_iffDrp n _).mp hp
      exact List.Pairwise.map _ (fun _ _ ne e => ne (ins_injDrp h h e).2) List.nodup_range
    · apply List.Pairwise.imp_of_mem _ ih
      intro p q hp hq ne x hx y hy e
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
      exact ne (ins_injDrp ((perms_iffDrp _ _).mp hp) ((perms_iffDrp _ _).mp hq) e).1
theorem lengthDrp (n : Nat) : (permsDrp n).length = factorial n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have aux (l : List Times) :
        (l.flatMap fun p => (List.range (n+1)).map (insDrp n p)).length = (n+1)*l.length := by
      induction l with
      | nil => simp
      | cons p l ih' =>
        rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih',
          List.length_cons,Nat.mul_succ,Nat.add_comm]
    rw [permsDrp,aux,ih,factorial]
theorem addDrp {α : Type} (l : List α) (f g : α → Nat) :
    sigma l (fun i => f i + g i) = sigma l f + sigma l g := by
  induction l <;> simp_all only [sigma,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] <;> omega
theorem constDrp {α : Type} (l : List α) (a : Nat) :
    sigma l (fun _ => a) = a * l.length := by
  induction l <;> simp_all [sigma,Nat.mul_succ,Nat.add_comm]
theorem perm_weightDrp {α : Type} {l k : List α} (h : l.Perm k) (f : α → Nat) :
    sigma l f = sigma k f := by
  induction h <;> simp_all only [sigma,List.map_cons,List.sum_cons] <;> omega
theorem congDrp {α : Type} (l : List α) (f g : α → Nat) (h : ∀ i ∈ l, f i = g i) :
    sigma l f = sigma l g := congrArg List.sum (List.map_congr_left h)
theorem commuteDrp {α β : Type} (l : List α) (k : List β) (f : α → β → Nat) :
    sigma l (fun x => sigma k (f x)) = sigma k (fun y => sigma l (fun x => f x y)) := by
  induction l with
  | nil => exact (Nat.zero_mul _).symm.trans (constDrp k 0).symm
  | cons a l ih =>
    change sigma k (f a) + sigma l (fun x => sigma k (f x)) =
      sigma k (fun y => f a y + sigma l (fun x => f x y))
    rw [addDrp,ih]
theorem lastDrp (n : Nat) (f : Times) :
    sigma (List.range (n+1)) f = sigma (List.range n) f + f n := by
  simp [sigma,List.range_succ]
theorem pointDrp (n i : Nat) (h : i<n) (a : Nat) :
    sigma (List.range n) (fun j => if j=i then a else 0) = a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [lastDrp]
    by_cases e : n=i
    · subst i
      have u := congDrp (List.range n) (fun j => if j=n then a else 0) (fun _ => 0)
        (fun j hj => ite_eq_right (Nat.ne_of_lt (List.mem_range.mp hj)))
      rw [u,constDrp]
      simp
    · rw [ih (by omega),ite_eq_right e,Nat.add_zero]
theorem exceptDrp (n i : Nat) (h : i<n) (f g : Times)
    (e : ∀ j, j<n → j ≠ i → f j = g j) :
    sigma (List.range n) f + g i = sigma (List.range n) g + f i := by
  rw [← pointDrp n i h (g i),← pointDrp n i h (f i),← addDrp,← addDrp]
  apply congDrp
  intro j hj
  by_cases t : j=i
  · simp [t,Nat.add_comm]
  · simp [t,e j (List.mem_range.mp hj) t]
theorem ins_statsDrp {n : Nat} {p : Times} (h : permDrp n p) (i : Nat) (hi : i<n) :
    dropsDrp (n+1) (insDrp n p i) + (if p i < i then 1 else 0) = dropsDrp n p + 1 ∧
    fixDrp (n+1) (insDrp n p i) + (if p i = i then 1 else 0) = fixDrp n p := by
  have g (j) (hj : j<n) (t : j ≠ i) : insDrp n p i j = p j := by
    simp [insDrp,swapDrp,t,Nat.ne_of_lt hj]
  have a := exceptDrp n i hi (fun j => if insDrp n p i j < j then 1 else 0)
    (fun j => if p j < j then 1 else 0) (fun j hj t => by rw [g j hj t])
  have b := exceptDrp n i hi (fun j => if insDrp n p i j = j then 1 else 0)
    (fun j => if p j = j then 1 else 0) (fun j hj t => by rw [g j hj t])
  have u : insDrp n p i n = p i := by simp [insDrp,swapDrp]
  have v : insDrp n p i i = n := by simp [insDrp,swapDrp,Nat.ne_of_lt hi,h.1]
  have r := (rangeDrp h i).mpr hi
  unfold dropsDrp fixDrp
  rw [lastDrp,lastDrp,u]
  rw [v] at a b
  simp only [r,Nat.ne_of_lt r,Nat.ne_of_gt hi,Nat.not_lt.mpr (Nat.le_of_lt hi),
    ite_true,ite_false] at a b ⊢
  omega
theorem end_statsDrp {n : Nat} {p : Times} (h : permDrp n p) :
    dropsDrp (n+1) (insDrp n p n) = dropsDrp n p ∧
    fixDrp (n+1) (insDrp n p n) = fixDrp n p + 1 := by
  have e : insDrp n p n = p := by
    funext i
    by_cases u : i = n <;> simp [insDrp,swapDrp,u]
  unfold dropsDrp fixDrp
  rw [e,lastDrp,lastDrp,h.1 n (Nat.le_refl _)]
  simp
def skipDrp (a j : Nat) := if j<a then j else j+1
def backDrp (a j : Nat) := if j<a then j else j-1
def liftDrp (a : Nat) (p : Times) : Times := fun j =>
  if j = a then a else skipDrp a (p (backDrp a j))
def eraseDrp (a : Nat) (p : Times) : Times := fun j => backDrp a (p (skipDrp a j))
theorem skip_neDrp (a j : Nat) : skipDrp a j ≠ a := by
  unfold skipDrp
  split <;> omega
theorem back_skipDrp (a j : Nat) : backDrp a (skipDrp a j) = j := by
  unfold skipDrp backDrp
  repeat split <;> try omega
theorem skip_backDrp {a j : Nat} (h : j ≠ a) : skipDrp a (backDrp a j) = j := by
  unfold skipDrp backDrp
  repeat split <;> try omega
theorem skip_eqDrp (a i j : Nat) : skipDrp a i = skipDrp a j ↔ i = j := by
  constructor
  · intro h
    simpa only [back_skipDrp] using congrArg (backDrp a) h
  · exact fun h => congrArg _ h
theorem skip_ltDrp (a i j : Nat) : skipDrp a i < skipDrp a j ↔ i < j := by
  unfold skipDrp
  repeat split <;> try omega
theorem skip_casesDrp (a j : Nat) : j = a ∨ ∃ i, j = skipDrp a i := by
  by_cases e : j = a
  · exact Or.inl e
  · exact Or.inr ⟨_,(skip_backDrp e).symm⟩
theorem lift_skipDrp (a : Nat) (p : Times) (j : Nat) :
    liftDrp a p (skipDrp a j) = skipDrp a (p j) := by
  simp only [liftDrp,skip_neDrp,ite_false,back_skipDrp]
theorem lift_permDrp {n : Nat} {p : Times} (h : permDrp n p) (a : Nat) (ha : a ≤ n) :
    permDrp (n+1) (liftDrp a p) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have bi : n ≤ backDrp a i := by unfold backDrp; split <;> omega
    simp only [liftDrp,ite_eq_right (show i ≠ a by omega),h.1 _ bi,
      skip_backDrp (show i ≠ a by omega)]
  · intro i j
    have t : liftDrp a p a = a := by simp [liftDrp]
    rcases skip_casesDrp a i with hi|⟨i,hi⟩ <;>
      rcases skip_casesDrp a j with hj|⟨j,hj⟩ <;> rw [hi,hj]
    · exact fun _ => rfl
    · rw [t,lift_skipDrp]
      exact fun e => False.elim (skip_neDrp _ _ e.symm)
    · rw [t,lift_skipDrp]
      exact fun e => False.elim (skip_neDrp _ _ e)
    · rw [lift_skipDrp,lift_skipDrp,skip_eqDrp,skip_eqDrp]
      exact h.2.1 _ _
  · intro j
    rcases skip_casesDrp a j with rfl|⟨i,rfl⟩
    · exact ⟨j,by simp [liftDrp]⟩
    · obtain ⟨k,rfl⟩ := h.2.2 i
      exact ⟨_,lift_skipDrp a p k⟩
theorem erase_liftDrp (a : Nat) (p : Times) : eraseDrp a (liftDrp a p) = p := by
  funext j
  simp only [eraseDrp,lift_skipDrp,back_skipDrp]
theorem lift_eraseDrp {n : Nat} {p : Times} (h : permDrp (n+1) p)
    (a : Nat) (ha : a ≤ n) (e : p a = a) :
    liftDrp a (eraseDrp a p) = p ∧ permDrp n (eraseDrp a p) := by
  have key (i) : skipDrp a (eraseDrp a p i) = p (skipDrp a i) := by
    apply skip_backDrp
    intro g
    exact skip_neDrp _ _ (h.2.1 _ _ (g.trans e.symm))
  refine ⟨?_,?_,?_,?_⟩
  · funext j
    rcases skip_casesDrp a j with rfl|⟨i,rfl⟩
    · simp [liftDrp,e]
    · rw [lift_skipDrp,key]
  · intro i hi
    have u : n+1 ≤ skipDrp a i := by unfold skipDrp; split <;> omega
    exact (skip_eqDrp a _ _).mp ((key i).trans (h.1 _ u))
  · intro i j eq
    have w := congrArg (skipDrp a) eq
    rw [key,key] at w
    exact (skip_eqDrp a _ _).mp (h.2.1 _ _ w)
  · intro j
    obtain ⟨k,u⟩ := h.2.2 (skipDrp a j)
    rcases skip_casesDrp a k with rfl|⟨i,rfl⟩
    · exact False.elim (skip_neDrp _ _ (u.symm.trans e))
    · exact ⟨i,(skip_eqDrp a _ _).mp ((key i).trans u)⟩
theorem skip_rangeDrp (n a : Nat) (ha : a ≤ n) :
    (a :: (List.range n).map (skipDrp a)).Perm (List.range (n+1)) := by
  have nd : (a :: (List.range n).map (skipDrp a)).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.nodup_range.map _ (fun i j t e =>
      t ((skip_eqDrp a i j).mp e))⟩
    intro e
    obtain ⟨i,_,g⟩ := List.mem_map.mp e
    exact skip_neDrp _ _ g
  apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
  intro j
  simp only [List.mem_cons,List.mem_map,List.mem_range]
  constructor
  · rintro (rfl|⟨i,hi,rfl⟩)
    · omega
    · unfold skipDrp
      split <;> omega
  · intro hj
    rcases skip_casesDrp a j with rfl|⟨i,rfl⟩
    · exact Or.inl rfl
    · unfold skipDrp at hj
      exact Or.inr ⟨i,by split at hj <;> omega,rfl⟩
theorem lift_statsDrp (n a : Nat) (ha : a ≤ n) (p : Times) :
    dropsDrp (n+1) (liftDrp a p) = dropsDrp n p ∧
    fixDrp (n+1) (liftDrp a p) = fixDrp n p + 1 := by
  unfold dropsDrp fixDrp
  rw [← perm_weightDrp (skip_rangeDrp n a ha),← perm_weightDrp (skip_rangeDrp n a ha)]
  have t : liftDrp a p a = a := by simp [liftDrp]
  simp [sigma,List.map_map,Function.comp_def,lift_skipDrp,skip_eqDrp,skip_ltDrp,t,Nat.add_comm]
theorem erase_statsDrp {n : Nat} {p : Times} (h : permDrp (n+1) p)
    (a : Nat) (ha : a ≤ n) (e : p a = a) :
    dropsDrp n (eraseDrp a p) = dropsDrp (n+1) p ∧
    fixDrp n (eraseDrp a p) + 1 = fixDrp (n+1) p := by
  have t := lift_statsDrp n a ha (eraseDrp a p)
  rw [(lift_eraseDrp h a ha e).1] at t
  exact ⟨t.1.symm,t.2.symm⟩
def hitsDrp (n d f : Nat) (p : Times) :=
  if dropsDrp n p = d ∧ fixDrp n p = f then 1 else 0
def numDrp (n d f : Nat) := sigma (permsDrp n) (hitsDrp n d f)
def derDrp (n d : Nat) := numDrp n d 0
theorem filteredDrp {α : Type} (l : List α) (q : α → Bool) (f : α → Nat) :
    sigma (l.filter q) f = sigma l (fun x => if q x then f x else 0) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases eq : q a <;> simp_all [sigma]
theorem fixed_listDrp (n a : Nat) (ha : a ≤ n) :
    ((permsDrp n).map (liftDrp a)).Perm
      ((permsDrp (n+1)).filter (fun p => decide (p a = a))) := by
  have nd : ((permsDrp n).map (liftDrp a)).Nodup := by
    apply List.Pairwise.map _ _ (nodupDrp n)
    intro p q ne e
    apply ne
    simpa only [erase_liftDrp] using congrArg (eraseDrp a) e
  apply (List.perm_ext_iff_of_nodup nd (List.Pairwise.filter _ (nodupDrp _))).mpr
  intro p
  simp only [List.mem_map,List.mem_filter,decide_eq_true_eq,perms_iffDrp]
  constructor
  · rintro ⟨q,h,rfl⟩
    exact ⟨lift_permDrp h a ha,by simp [liftDrp]⟩
  · rintro ⟨h,e⟩
    obtain ⟨u,g⟩ := lift_eraseDrp h a ha e
    exact ⟨_,g,u⟩
theorem specifiedDrp (n a : Nat) (ha : a ≤ n) (d f : Nat) :
    sigma (permsDrp (n+1)) (fun p => if p a = a then hitsDrp (n+1) d (f+1) p else 0) =
      numDrp n d f := by
  have e := perm_weightDrp (fixed_listDrp n a ha) (hitsDrp (n+1) d (f+1))
  rw [filteredDrp] at e
  simp only [decide_eq_true_eq] at e
  rw [← e]
  simp [numDrp,sigma,List.map_map,Function.comp_def,hitsDrp,(lift_statsDrp n a ha _).1,
    (lift_statsDrp n a ha _).2]
  rfl
theorem fixed_countDrp (n d f : Nat) :
    (f+1) * numDrp (n+1) d (f+1) = (n+1) * numDrp n d f := by
  let F (p : Times) (a : Nat) := if p a = a then hitsDrp (n+1) d (f+1) p else 0
  have u (p : Times) : sigma (List.range (n+1)) (F p) = (f+1)*hitsDrp (n+1) d (f+1) p := by
    by_cases e : dropsDrp (n+1) p = d ∧ fixDrp (n+1) p = f+1
    · simp only [F,hitsDrp,e,true_and,ite_true,Nat.mul_one]
      exact e.2
    · simp only [F,hitsDrp,ite_eq_right e,ite_self,Nat.mul_zero,constDrp,Nat.zero_mul]
  have v := commuteDrp (permsDrp (n+1)) (List.range (n+1)) F
  simp only [u,sigma_mul] at v
  have z := congDrp (List.range (n+1)) (fun a => sigma (permsDrp (n+1)) (fun p => F p a))
    (fun _ => numDrp n d f)
    (fun a ha => specifiedDrp n a (Nat.le_of_lt_succ (List.mem_range.mp ha)) d f)
  rw [z,constDrp,List.length_range,Nat.mul_comm (numDrp n d f)] at v
  exact v
theorem one_fixedDrp (n d : Nat) :
    numDrp (n+1) d 1 = (n+1) * derDrp n d := by
  simpa only [derDrp,Nat.zero_add,Nat.one_mul] using fixed_countDrp n d 0
theorem sigma_expandDrp (n : Nat) (f : Times → Nat) :
    sigma (permsDrp (n+1)) f = sigma (permsDrp n)
      (fun p => sigma (List.range (n+1)) (fun i => f (insDrp n p i))) := by
  rw [permsDrp]
  induction permsDrp n with
  | nil => rfl
  | cons p l ih =>
    simp only [List.flatMap_cons,sigma,List.map_append,List.sum_append,List.map_cons,
      List.sum_cons,List.map_map,Function.comp_def] at *
    rw [ih]
theorem der_rowDrp {n : Nat} {p : Times} (h : permDrp n p) (k : Nat) :
    sigma (List.range (n+1)) (fun i => hitsDrp (n+1) (k+1) 0 (insDrp n p i)) =
      (k+1) * hitsDrp n (k+1) 0 p + (n-k) * hitsDrp n k 0 p + hitsDrp n k 1 p := by
  rw [lastDrp]
  have z : hitsDrp (n+1) (k+1) 0 (insDrp n p n) = 0 := by simp [hitsDrp,(end_statsDrp h).2]
  rw [z,Nat.add_zero]
  let F (i : Nat) := hitsDrp (n+1) (k+1) 0 (insDrp n p i)
  have step (i) (hi : i ∈ List.range n) := ins_statsDrp h i (List.mem_range.mp hi)
  by_cases u : dropsDrp n p = k+1 ∧ fixDrp n p = 0
  · have e := congDrp (List.range n) F (fun i => if p i < i then 1 else 0) (by
      intro i hi
      obtain ⟨a,b⟩ := step i hi
      unfold F hitsDrp
      split at a <;> split at b <;> split <;> omega)
    rw [e]
    change dropsDrp n p = _
    simp [hitsDrp,u.1,u.2]
  by_cases v : dropsDrp n p = k ∧ fixDrp n p = 0
  · have e := congDrp (List.range n) (fun i => F i + (if p i < i then 1 else 0)) (fun _ => 1) (by
      intro i hi
      obtain ⟨a,b⟩ := step i hi
      unfold F hitsDrp
      split at a <;> split at b <;> split <;> omega)
    rw [addDrp,constDrp,List.length_range,Nat.one_mul] at e
    change sigma (List.range n) F + dropsDrp n p = n at e
    change sigma (List.range n) F = _
    simp [hitsDrp,v.1,v.2]
    omega
  by_cases w : dropsDrp n p = k ∧ fixDrp n p = 1
  · have e := congDrp (List.range n) F (fun i => if p i = i then 1 else 0) (by
      intro i hi
      obtain ⟨a,b⟩ := step i hi
      unfold F hitsDrp
      split at a <;> split at b <;> split <;> omega)
    rw [e]
    change fixDrp n p = _
    simp [hitsDrp,w.1,w.2]
  · have e := congDrp (List.range n) F (fun _ => 0) (by
      intro i hi
      obtain ⟨a,b⟩ := step i hi
      unfold F hitsDrp
      split at a <;> split at b <;> split <;> omega)
    rw [e]
    simp [hitsDrp,u,v,w,constDrp]
theorem der_recDrp (n k : Nat) :
    derDrp (n+1) (k+1) = (k+1) * derDrp n (k+1) + (n-k) * derDrp n k + numDrp n k 1 := by
  unfold derDrp numDrp
  rw [sigma_expandDrp,← sigma_mul,← sigma_mul,← addDrp,← addDrp]
  exact congDrp _ _ _ (fun p hp => der_rowDrp ((perms_iffDrp n p).mp hp) k)
theorem der_zeroDrp (n : Nat) : derDrp (n+1) 0 = 0 := by
  have u (p : Times) (hp : p ∈ permsDrp (n+1)) : hitsDrp (n+1) 0 0 p = 0 := by
    have h := (perms_iffDrp _ _).mp hp
    have t := (rangeDrp h n).mpr (Nat.lt_succ_self n)
    unfold hitsDrp dropsDrp fixDrp
    rw [lastDrp,lastDrp]
    repeat split <;> try omega
  unfold derDrp numDrp
  rw [congDrp _ _ (fun _ => 0) u,constDrp,Nat.zero_mul]
theorem der_oneDrp (n : Nat) (h : 2 ≤ n) : derDrp n 1 = 1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc,der_recDrp (2+m) 0,ih (by omega),Nat.add_comm 2 m,one_fixedDrp]
    simp [der_zeroDrp]
theorem der_two_stepDrp (n : Nat) (h : 3 ≤ n) :
    derDrp (n+1) 2 = 2 * derDrp n 2 + (n-1) + n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [der_recDrp (n+1) 1,one_fixedDrp,der_oneDrp n (by omega),der_oneDrp (n+1) (by omega)]
    simp
def HDrp (n : Nat) := 2^(n-1) - n
theorem der_two_exactDrp (n : Nat) (h : 3 ≤ n) :
    derDrp n 2 + 2*n + 1 = 2^n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc,Nat.pow_succ,der_two_stepDrp (3+m) (by omega)]
    omega
theorem H_exactDrp (n : Nat) (h : 3 ≤ n) : HDrp n + n = 2^(n-1) ∧ 1 ≤ HDrp n := by
  have eq := der_two_exactDrp n h
  rw [show 2^n=2^(n-1)*2 by rw [← Nat.pow_succ,show (n-1).succ=n by omega]] at eq
  unfold HDrp
  omega
theorem der_twoDrp (n : Nat) (h : 3 ≤ n) : derDrp n 2 = 2*HDrp n-1 := by
  have eq := der_two_exactDrp n h
  rw [show 2^n=2^(n-1)*2 by rw [← Nat.pow_succ,show (n-1).succ=n by omega]] at eq
  unfold HDrp
  omega
theorem sum_one_partsDrp (n : Nat) :
    sumDrp chooseSpc (n+1) 1 = (n+1) * derDrp (n+1) 2 + numDrp (n+1) 2 1 := by
  unfold sumDrp derDrp numDrp
  rw [← sigma_mul,← addDrp]
  apply congDrp
  intro p _
  unfold hitsDrp
  by_cases d : dropsDrp (n+1) p = 2
  · by_cases z : fixDrp (n+1) p = 0
    · simp [d,z,show 1+(n+1)-1 = n+1 by omega,chooseSpc_next]
    · by_cases w : fixDrp (n+1) p = 1
      · simp [d,w,chooseSpc_self]
      · simp [d,z,w,show ¬fixDrp (n+1) p ≤ 1 by omega]
  · simp [d]
theorem H_stepDrp (n : Nat) (h : 3 ≤ n) :
    HDrp (n+1) = 2*HDrp n + n-1 := by
  have e := (H_exactDrp n h).1
  have u := (H_exactDrp (n+1) (by omega)).1
  rw [show n+1-1=(n-1).succ by omega,Nat.pow_succ] at u
  omega
theorem sum_oneDrp (r : Nat) (h : 4 ≤ r) :
    sumDrp chooseSpc r 1 = r * (2*HDrp r-1) + r * (2*HDrp (r-1)-1) ∧
    sumDrp chooseSpc r 1 = r * (3*HDrp r-r) := by
  cases r with
  | zero => omega
  | succ n =>
    have h3 : 3 ≤ n := by omega
    rw [sum_one_partsDrp,one_fixedDrp,der_twoDrp n h3,der_twoDrp (n+1) (by omega)]
    constructor
    · rfl
    · rw [← Nat.mul_add]
      congr 1
      have := H_stepDrp n h3
      have := (H_exactDrp n h3).2
      omega
theorem monotoneDrp {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ i ∈ l, f i ≤ g i) : sigma l f ≤ sigma l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    exact Nat.add_le_add (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))
theorem sum_lowerDrp (C : Nat → Nat → Nat) (r s : Nat) (h : 3 ≤ r) :
    C (s+r-1) (r-1) ≤ sumDrp C r s := by
  have e := der_twoDrp r h
  have u := (H_exactDrp r h).2
  have w : 1 ≤ derDrp r 2 := by omega
  have v := Nat.mul_le_mul_left (C (s+r-1) (r-1)) w
  rw [Nat.mul_one] at v
  apply Nat.le_trans v
  unfold derDrp numDrp sumDrp
  rw [← sigma_mul]
  apply monotoneDrp
  intro p _
  by_cases z : dropsDrp r p = 2 ∧ fixDrp r p = 0
  · simp [hitsDrp,z.1,z.2]
  · simp [hitsDrp,z]
theorem four_halfDrp :
    sumDrp chooseSpc 4 1 = 2 * (HDrp 4 * chooseSpc (1+4-1) (4-1)) := by
  rw [(sum_oneDrp 4 (by omega)).2]
  rfl
theorem choose_monoDrp (n m k : Nat) (h : n ≤ m) : chooseSpc n k ≤ chooseSpc m k := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih =>
    apply Nat.le_trans ih
    cases k with
    | zero => simp [chooseSpc]
    | succ k => rw [chooseSpc]; omega
theorem sum_upperDrp (r s : Nat) :
    sumDrp chooseSpc r s ≤ factorial r * chooseSpc (s+r-1) (r-1) := by
  unfold sumDrp
  rw [Nat.mul_comm,← lengthDrp,← constDrp]
  apply monotoneDrp
  intro p _
  split
  · apply choose_monoDrp
    omega
  · exact Nat.zero_le _
theorem sum_boundsDrp (r s : Nat) (h : 3 ≤ r) :
    chooseSpc (s+r-1) (r-1) ≤ sumDrp chooseSpc r s ∧
    sumDrp chooseSpc r s ≤ factorial r * chooseSpc (s+r-1) (r-1) :=
  ⟨sum_lowerDrp _ _ _ h,sum_upperDrp _ _⟩
theorem sum_ratioDrp (r : Nat) (h : 4 ≤ r) :
    sumDrp chooseSpc r 1 + r * chooseSpc (1+r-1) (r-1) =
    3 * HDrp r * chooseSpc (1+r-1) (r-1) := by
  have h0 : 0 < r := by omega
  have e : chooseSpc (1+r-1) (r-1) = r := by
    rw [show 1+r-1 = (r-1)+1 by omega,chooseSpc_next]
    omega
  have v : r ≤ 3 * HDrp r := by
    have u := H_stepDrp (r-1) (by omega)
    rw [show r-1+1 = r by omega] at u
    have w := (H_exactDrp (r-1) (by omega)).2
    omega
  rw [e,(sum_oneDrp r h).2,Nat.mul_comm r (3 * HDrp r - r),← Nat.add_mul,Nat.sub_add_cancel v]
def stableDrp (n : Nat) (p c : Times) := ∀ i, i < n → c (p i) = c i
def sameDrp (n : Nat) (p : Times) (i j : Nat) := ∀ c, stableDrp n p c → c i = c j
def singleDrp (n : Nat) (p : Times) := ∀ i, i < n → ∀ j, j < n → sameDrp n p i j
noncomputable def markDrp (n : Nat) (p : Times) : Nat :=
  @ite Nat (singleDrp n p) (Classical.propDecidable _) 1 0
noncomputable def cycDrp (n d : Nat) :=
  sigma (permsDrp n) (fun p => markDrp n p * hitsDrp n d 0 p)
theorem single_insertDrp {n : Nat} {p : Times} (h : permDrp n p) (i : Nat) (hi : i<n) :
    singleDrp (n+1) (insDrp n p i) ↔ singleDrp n p := by
  have a : insDrp n p i i = n := by simp [insDrp,swapDrp,Nat.ne_of_lt hi,h.1]
  have b : insDrp n p i n = p i := by simp [insDrp,swapDrp]
  have v (j) (hj : j<n) (e : j ≠ i) : insDrp n p i j = p j := by
    simp [insDrp,swapDrp,e,Nat.ne_of_lt hj]
  constructor
  · intro s x hx y hy c hc
    let d := fun j => if j=n then c i else c j
    have o (j) (hj : j<n) : d j = c j := ite_eq_right (Nat.ne_of_lt hj)
    have t : stableDrp (n+1) (insDrp n p i) d := by
      intro j hj
      by_cases r : j=n
      · subst j
        rw [b,o _ ((rangeDrp h i).mpr hi),hc i hi]
        simp [d]
      by_cases e : j=i
      · subst j
        rw [a,o _ hi]
        simp [d]
      rw [v j (by omega) e,o _ ((rangeDrp h j).mpr (by omega)),hc _ (by omega),o _ (by omega)]
    rw [← o x hx,← o y hy]
    exact s _ (by omega) _ (by omega) d t
  · intro s x hx y hy c hc
    have w := hc i (by omega)
    rw [a] at w
    have t : stableDrp n p c := by
      intro j hj
      by_cases e : j=i
      · subst j
        rw [← b,hc _ (by omega),w]
      · rw [← v j hj e,hc _ (by omega)]
    have all (j) (hj : j<n+1) : c j = c i := by
      by_cases e : j=n
      · exact e ▸ w
      · exact s _ (by omega) i hi c t
    exact (all _ hx).trans (all _ hy).symm
theorem single_nofixDrp {n : Nat} {p : Times} (h : permDrp n p) (hn : 2 ≤ n)
    (q : singleDrp n p) : fixDrp n p = 0 := by
  have u (i) (hi : i<n) : p i ≠ i := by
    intro e
    let c := fun j => if j=i then 1 else 0
    have cst : stableDrp n p c := by
      intro j _
      by_cases a : j=i
      · rw [a,e]
      · have g : p j ≠ i := fun w => a (h.2.1 j i (w.trans e.symm))
        simp [c,g,a]
    by_cases a : 0=i
    · have g := q 1 (by omega) i hi c cst
      simp [c,show 1 ≠ i by omega] at g
    · have g := q 0 (by omega) i hi c cst
      simp [c,a] at g
  unfold fixDrp
  rw [congDrp _ _ (fun _ => 0) (fun i hi => ite_eq_right (u i (List.mem_range.mp hi))),constDrp,
    Nat.zero_mul]
theorem cycle_rowDrp {n : Nat} {p : Times} (h : permDrp n p) (hn : 2 ≤ n) (k : Nat) :
    sigma (List.range (n+1)) (fun i =>
      markDrp (n+1) (insDrp n p i) * hitsDrp (n+1) (k+1) 0 (insDrp n p i)) =
    (k+1)*(markDrp n p * hitsDrp n (k+1) 0 p) + (n-k)*(markDrp n p * hitsDrp n k 0 p) := by
  have eq (i) (hi : i ∈ List.range (n+1)) :
      markDrp (n+1) (insDrp n p i) * hitsDrp (n+1) (k+1) 0 (insDrp n p i) =
      markDrp n p * hitsDrp (n+1) (k+1) 0 (insDrp n p i) := by
    by_cases t : i=n
    · subst i
      simp [hitsDrp,(end_statsDrp h).2]
    · have r := List.mem_range.mp hi
      have step := single_insertDrp h i (by omega)
      unfold markDrp
      by_cases g : singleDrp n p
      · simp only [ite_eq_left (step.mpr g),ite_eq_left g]
      · simp only [ite_eq_right (fun w => g (step.mp w)),ite_eq_right g]
  rw [congDrp _ _ _ eq,sigma_mul,der_rowDrp h k]
  by_cases q : singleDrp n p
  · have z : hitsDrp n k 1 p = 0 := by simp [hitsDrp,single_nofixDrp h hn q]
    simp [z,markDrp,q]
  · simp [markDrp,q]
theorem cyc_recDrp (n k : Nat) (hn : 2 ≤ n) :
    cycDrp (n+1) (k+1) = (k+1)*cycDrp n (k+1) + (n-k)*cycDrp n k := by
  unfold cycDrp
  rw [sigma_expandDrp,← sigma_mul,← sigma_mul,← addDrp]
  exact congDrp _ _ _ (fun p hp => cycle_rowDrp ((perms_iffDrp _ p).mp hp) hn k)
theorem cyc_zeroDrp (n : Nat) (hn : 1 ≤ n) : cycDrp n 0 = 0 := by
  have e : derDrp n 0 = 0 := by cases n with
    | zero => omega
    | succ n => exact der_zeroDrp n
  apply Nat.eq_zero_of_le_zero
  apply Nat.le_trans _ (Nat.le_of_eq e)
  apply monotoneDrp
  intro p _
  unfold markDrp
  split <;> simp
theorem cyc_one_baseDrp : cycDrp 2 1 = 1 := by
  apply Eq.trans _ (der_oneDrp 2 (by omega))
  apply congDrp
  intro p hp
  have h := (perms_iffDrp 2 _).mp hp
  by_cases t : fixDrp 2 p = 0
  · have r := (rangeDrp h 0).mpr (by omega)
    have u : p 0 = 1 := by
      unfold fixDrp at t
      rw [lastDrp,lastDrp] at t
      split at t <;> omega
    have q : singleDrp 2 p := by
      intro i hi j hj c hc
      have a := hc 0 (by omega)
      rw [u] at a
      have b (k) (hk : k<2) : c k = c 0 := by
        rcases show k=0 ∨ k=1 by omega with rfl|rfl
        · rfl
        · exact a
      exact (b _ hi).trans (b _ hj).symm
    simp [markDrp,q]
  · simp [hitsDrp,t]
theorem cyc_oneDrp (n : Nat) (h : 2 ≤ n) : cycDrp n 1 = 1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  induction m with
  | zero => exact cyc_one_baseDrp
  | succ m ih =>
    rw [← Nat.add_assoc,cyc_recDrp (2+m) 0 (by omega),ih (by omega),cyc_zeroDrp (2+m) (by omega)]
    simp
theorem cyc_twoDrp (n : Nat) (h : 2 ≤ n) : cycDrp n 2 + n = 2^(n-1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  induction m with
  | zero =>
    have e : cycDrp 2 2 ≤ derDrp 2 2 := by
      apply monotoneDrp
      intro p _
      unfold markDrp
      split <;> simp
    have z : derDrp 2 2 = 0 := by rfl
    rw [show cycDrp 2 2 = 0 by omega]
  | succ m ih =>
    rw [← Nat.add_assoc 2 m 1,cyc_recDrp (2+m) 1 (by omega),cyc_oneDrp (2+m) (by omega),
      show 2+m+1-1 = (2+m-1).succ by omega,Nat.pow_succ,show 1+1 = 2 by rfl]
    omega
def sourcesDrp (n : Nat) (p : Times) := (List.range n).filter (fun i => decide (p i < i))
theorem sources_lengthDrp (n : Nat) (p : Times) : (sourcesDrp n p).length = dropsDrp n p := by
  have u := filteredDrp (List.range n) (fun i => decide (p i < i)) (fun _ => 1)
  rw [constDrp,Nat.one_mul] at u
  simp only [decide_eq_true_eq] at u
  exact u
theorem zero_fix_iffDrp (n : Nat) (p : Times) : fixDrp n p = 0 ↔ ∀ i, i<n → p i ≠ i := by
  constructor
  · intro e i hi t
    have v := pointDrp n i hi 1
    have z : 1 ≤ fixDrp n p := by
      apply Nat.le_trans (Nat.le_of_eq v.symm)
      apply monotoneDrp
      intro j _
      by_cases a : j=i
      · simp [a,t]
      · simp [a]
    omega
  · intro g
    unfold fixDrp
    rw [congDrp _ _ (fun _ => 0) (fun i hi => ite_eq_right (g i (List.mem_range.mp hi))),constDrp,
      Nat.zero_mul]
theorem cycle_sourceDrp {n : Nat} {p : Times} (h : permDrp n p) (z : fixDrp n p = 0)
    (i : Nat) (hi : i<n) : ∃ j ∈ sourcesDrp n p, sameDrp n p i j := by
  suffices ∀ b i : Nat, i<n → n ≤ i+b → ∃ j ∈ sourcesDrp n p, sameDrp n p i j from
    this n i hi (by omega)
  intro b
  induction b with
  | zero => intro i t u; omega
  | succ b ih =>
    intro k hk bk
    by_cases e : p k < k
    · exact ⟨k,by simp [sourcesDrp,hk,e],fun _ _ => rfl⟩
    · have u := (zero_fix_iffDrp _ _).mp z k hk
      obtain ⟨j,hj,r⟩ := ih (p k) ((rangeDrp h k).mpr hk) (by omega)
      exact ⟨j,hj,fun c hc => (hc k hk).symm.trans (r c hc)⟩
def pairDrp (n : Nat) (p : Times) := ∃ a b,
  sourcesDrp n p = [a,b] ∧ ¬sameDrp n p a b ∧
  ∀ i, i<n → sameDrp n p i a ∨ sameDrp n p i b
theorem pair_iffDrp {n : Nat} {p : Times} (h : permDrp n p)
    (d : dropsDrp n p = 2) (z : fixDrp n p = 0) : pairDrp n p ↔ ¬ singleDrp n p := by
  constructor
  · rintro ⟨a,b,e,u,_⟩ s
    have m (i) (hi : i ∈ sourcesDrp n p) : i<n :=
      List.mem_range.mp (List.mem_filter.mp hi).1
    exact u (s a (m _ (by simp [e])) b (m _ (by simp [e])))
  · intro notOne
    have v := (sources_lengthDrp n p).trans d
    obtain ⟨a,b,e⟩ : ∃ a b, sourcesDrp n p = [a,b] := by
      revert v
      cases sourcesDrp n p with
      | nil => simp
      | cons a l =>
        cases l with
        | nil => simp
        | cons b l => simp
    have all (i) (hi : i<n) : sameDrp n p i a ∨ sameDrp n p i b := by
      obtain ⟨j,m,r⟩ := cycle_sourceDrp h z i hi
      rw [e] at m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · exact Or.inl r
      · exact Or.inr r
    refine ⟨a,b,e,?_,all⟩
    intro t
    apply notOne
    intro i hi j hj c hc
    have u (k) (hk : k<n) : c k = c b := by
      rcases all k hk with q|q
      · exact (q c hc).trans (t c hc)
      · exact q c hc
    exact (u i hi).trans (u j hj).symm
noncomputable def doubleMarkDrp (n : Nat) (p : Times) : Nat :=
  @ite Nat (pairDrp n p) (Classical.propDecidable _) 1 0
noncomputable def twinsDrp (n : Nat) :=
  sigma (permsDrp n) (fun p => doubleMarkDrp n p * hitsDrp n 2 0 p)
theorem split_countDrp (n : Nat) : cycDrp n 2 + twinsDrp n = derDrp n 2 := by
  unfold cycDrp twinsDrp derDrp numDrp
  rw [← addDrp]
  apply congDrp
  intro p hp
  by_cases q : dropsDrp n p = 2 ∧ fixDrp n p = 0
  · have h := pair_iffDrp ((perms_iffDrp _ _).mp hp) q.1 q.2
    by_cases s : singleDrp n p
    · have v : ¬ pairDrp n p := fun a => h.mp a s
      simp [markDrp,doubleMarkDrp,s,v]
    · have v := h.mpr s
      simp [markDrp,doubleMarkDrp,s,v]
  · simp [hitsDrp,q]
theorem single_doubleDrp (n : Nat) (hn : 3 ≤ n) :
    cycDrp n 2 = 2^(n-1) - n ∧ twinsDrp n = 2^(n-1) - 1 - n := by
  have a := split_countDrp n
  have b := cyc_twoDrp n (by omega)
  have c := der_twoDrp n hn
  unfold HDrp at c
  omega
def iterateDrp (p : Times) (i : Nat) : Nat → Nat
  | 0 => i
  | k+1 => p (iterateDrp p i k)
theorem pointwiseDrp (l : List Nat) (f g : Times) (u : ∀ i ∈ l, f i ≤ g i)
    (e : sigma l f = sigma l g) : ∀ i ∈ l, f i = g i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have v (i) (hi : i ∈ l) := u i (List.mem_cons_of_mem _ hi)
    have w := monotoneDrp l f g v
    have h := u a (by simp)
    change f a + sigma l f = g a + sigma l g at e
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · omega
    · exact ih v (by omega) i hi
theorem same_orbitDrp {n : Nat} {p : Times} (h : permDrp n p) (i j : Nat) (hi : i<n) :
    sameDrp n p i j ↔ ∃ k, iterateDrp p i k = j := by
  constructor
  · intro u
    classical
    let c : Times := fun a => if ∃ k, iterateDrp p i k = a then 1 else 0
    have grow (a) (_ : a ∈ List.range n) : c a ≤ c (p a) := by
      unfold c
      split
      · next t =>
        obtain ⟨k,rfl⟩ := t
        rw [ite_eq_left (show ∃ m, iterateDrp p i m = p (iterateDrp p i k) from ⟨k+1,rfl⟩)]
        exact Nat.le_refl _
      · exact Nat.zero_le _
    have eq : sigma (List.range n) c = sigma (List.range n) (fun a => c (p a)) := by
      simpa only [sigma,List.map_map,Function.comp_def] using (perm_weightDrp (listDrp h) c).symm
    have v : stableDrp n p c := fun a ha =>
      (pointwiseDrp _ _ _ grow eq a (List.mem_range.mpr ha)).symm
    have g := u c v
    have t : ∃ m, iterateDrp p i m = i := ⟨0,rfl⟩
    unfold c at g
    rw [ite_eq_left t] at g
    split at g
    · assumption
    · contradiction
  · rintro ⟨k,rfl⟩ c hc
    have v (m) : iterateDrp p i m < n ∧ c i = c (iterateDrp p i m) := by
      induction m with
      | zero => exact ⟨hi,rfl⟩
      | succ m ih =>
        rw [iterateDrp]
        exact ⟨(rangeDrp h _).mpr ih.1,ih.2.trans (hc _ ih.1).symm⟩
    exact (v k).2
def exampleDrp (r : Nat) : Times := fun i =>
  if r ≤ i then i else if i = 0 then 2 else if i = 1 then 0 else if i+1 = r then 1 else i+1
theorem example_permDrp (r : Nat) (hr : 3 ≤ r) : permDrp r (exampleDrp r) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    simp [exampleDrp,hi]
  · intro i j e
    unfold exampleDrp at e
    repeat split at e <;> try omega
  · intro j
    by_cases t : r ≤ j
    · exact ⟨j,by simp [exampleDrp,t]⟩
    by_cases a : j=0
    · exact ⟨1,by simp [exampleDrp,(show ¬r≤1 by omega),a]⟩
    by_cases b : j=1
    · exact ⟨r-1,by unfold exampleDrp; repeat split <;> try omega⟩
    by_cases d : j=2
    · exact ⟨0,by simp [exampleDrp,(show ¬r≤0 by omega),d]⟩
    exact ⟨j-1,by unfold exampleDrp; repeat split <;> try omega⟩
theorem example_singleDrp (r : Nat) (hr : 3 ≤ r) : singleDrp r (exampleDrp r) := by
  intro i hi j hj c hc
  have all (m) (hm : m<r) : c m = c 0 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      by_cases a : m=0
      · have e : exampleDrp r (m+1) = 0 := by
          simp [a,exampleDrp,show ¬r≤1 by omega]
        exact ((hc _ hm).symm.trans (congrArg c e))
      by_cases b : m=1
      · have e : exampleDrp r 0 = m+1 := by
          simp [b,exampleDrp,show ¬r≤0 by omega]
        rw [← e]
        exact hc _ (by omega)
      have e : exampleDrp r m = m+1 := by
        simp [exampleDrp,a,b,show ¬r≤m by omega,show m+1 ≠ r by omega]
      rw [← e,hc _ (by omega)]
      exact ih (by omega)
  exact (all i hi).trans (all j hj).symm
theorem example_statsDrp (r : Nat) (hr : 3 ≤ r) :
    exampleDrp r ∈ permsDrp r ∧ dropsDrp r (exampleDrp r) = 2 ∧ fixDrp r (exampleDrp r) = 0 := by
  have h := example_permDrp r hr
  refine ⟨(perms_iffDrp _ _).mpr h,?_,single_nofixDrp h (by omega) (example_singleDrp r hr)⟩
  have e (i) (hi : i ∈ List.range r) :
      (if exampleDrp r i < i then 1 else 0) =
      (if i=1 then 1 else 0) + (if i=r-1 then 1 else 0) := by
    have := List.mem_range.mp hi
    unfold exampleDrp
    repeat split <;> try omega
  unfold dropsDrp
  rw [congDrp _ _ _ e,addDrp,pointDrp _ _ (by omega),pointDrp _ _ (by omega)]
end Circle
namespace Circle
def readSep (a : Block) (i : Nat) := a[i]?.getD 0
theorem read_mapSep {r i : Nat} (f : Times) (h : i < r) :
    readSep ((List.range r).map f) i = f i := by
  simp only [readSep,List.getElem?_map,List.getElem?_eq_getElem (show i < (List.range r).length by simpa),
    List.getElem_range,Option.map_some,Option.getD_some]
theorem rebuildSep {r : Nat} {a : Block} (ha : a.length = r) :
    (List.range r).map (readSep a) = a := by
  apply List.ext_getElem (by simp [ha])
  intro i hi hj
  simp only [List.getElem_map,List.getElem_range,readSep,List.getElem?_eq_getElem hj,Option.getD_some]
theorem read_sumSep {r : Nat} {a : Block} (ha : a.length = r) :
    sigma (List.range r) (readSep a) = a.sum := by rw [sigma,rebuildSep ha]
theorem eq_readSep {r : Nat} {a b : Block} (ha : a.length = r) (hb : b.length = r)
    (e : ∀ i, i < r → readSep a i = readSep b i) : a=b := by
  exact (rebuildSep ha).symm.trans ((List.map_congr_left fun i hi =>
    e i (List.mem_range.mp hi)).trans (rebuildSep hb))
theorem perm_readSep {r : Nat} {a : Block} (ha : a.Perm (List.range r)) :
    ∃ p, permDrp r p ∧ (List.range r).map p = a := by
  let p : Times := fun i => if i < r then readSep a i else i
  have e : (List.range r).map p = a := by
    have t : a.length = r := by simpa using ha.length_eq
    exact (List.map_congr_left fun i hi => ite_eq_left (List.mem_range.mp hi)).trans (rebuildSep t)
  have u (i : Nat) (hi : i<r) : p i < r := by
    apply List.mem_range.mp
    rw [← ha.mem_iff,← e]
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  have b (i : Nat) (hi : r ≤ i) : p i = i := ite_eq_right (by omega)
  have g (i j : Nat) (hj : j < r) (ij : i < j) : p i ≠ p j := by
    have nd := ha.nodup_iff.mpr List.nodup_range
    rw [← e] at nd
    have ne := List.pairwise_iff_getElem.mp nd i j (by simp; omega) (by simpa) ij
    simpa only [List.getElem_map,List.getElem_range] using ne
  refine ⟨p,⟨b,?_,?_⟩,e⟩
  · intro i j eq
    by_cases hi : i < r
    · by_cases hj : j < r
      · have := g i j hj
        have := g j i hi
        omega
      · have := u i hi
        have := b j (by omega)
        omega
    · have := b i (by omega)
      by_cases hj : j < r
      · have := u j hj
        omega
      · have := b j (by omega)
        omega
  · intro j
    by_cases hj : j < r
    · have h := ha.mem_iff.mpr (List.mem_range.mpr hj)
      rw [← e] at h
      obtain ⟨i,_,w⟩ := List.mem_map.mp h
      exact ⟨i,w⟩
    · exact ⟨j,b j (by omega)⟩
variable {n r s : Nat} [NeZero n]
def startsSep (n : Nat) [NeZero n] (a : Block) (i : Nat) := Fin.ofNat n (readSep a i)
def walksSep (r : Nat) (x : Nat → Fin n) (a : Times) : Walks n :=
  (List.range r).map fun i => (x i,a i)
def endSep (x : Nat → Fin n) (a : Times) (i : Nat) := x i + Fin.ofNat n (a i)
omit [NeZero n] in
theorem spanSep (x : Nat → Fin n) (a : Times) : span (walksSep r x a) = sigma (List.range r) a := by
  simp [span,walksSep,sigma,Function.comp_def]
omit [NeZero n] in
theorem initSep (x : Nat → Fin n) (a : Times) :
    (walksSep r x a).map Prod.fst = (List.range r).map x := by
  simp [walksSep,Function.comp_def]
theorem endsSep (x : Nat → Fin n) (a : Times) :
    ends (walksSep r x a) = (List.range r).map (endSep x a) := by
  simp [walksSep,ends,Function.comp_def,endSep]
omit [NeZero n] in
theorem rebuild_walksSep (x : Nat → Fin n) (w : Walks n)
    (h : (List.range r).map x = w.map Prod.fst) :
    walksSep r x (readSep (w.map Prod.snd)) = w := by
  have z : (w.map Prod.snd).length = r := by
    have := congrArg List.length h
    simp at *
    omega
  have t := rebuildSep z
  generalize readSep (w.map Prod.snd) = a at *
  apply List.ext_getElem (by simp [walksSep]; simpa using congrArg List.length h)
  intro i hi hj
  simp only [walksSep,List.getElem_map,List.getElem_range]
  have p := congrArg (fun l : List (Fin n) => l[i]?) h
  have q := congrArg (fun l : Block => l[i]?) t
  have v : i < (List.range r).length := by simpa [walksSep] using hi
  simp only [List.getElem?_map,List.getElem?_eq_getElem v,List.getElem_range,
    List.getElem?_eq_getElem hj,Option.map_some,Option.some.injEq] at p q
  rw [p,q]
theorem matchingSep (x : Nat → Fin n) (a : Times)
    (massEq : sigma (List.range r) a = 2*n+s) (hs : s<n) :
    (∀ v, 2 ≤ visits (walksSep r x a) v) ↔
      ∃ p g : Times, permDrp r p ∧ sigma (List.range r) g = s ∧
        ∀ i, i < r → endSep x a i = endSep (x ∘ p) g i := by
  rw [slack_matching _ s (by rw [spanSep,massEq]) hs]
  constructor
  · rintro ⟨w,h,q,b⟩
    obtain ⟨v,l,e⟩ := perm_liftD (fun y : Fin n × Nat => y.1 + Fin.ofNat n y.2) w _ q
    rw [initSep] at h
    obtain ⟨ys,j,t⟩ := perm_liftD x (List.range r) (v.map Prod.fst)
      (h ▸ (l.symm.map Prod.fst))
    obtain ⟨p,hp,ep⟩ := perm_readSep j
    rw [← ep,List.map_map] at t
    have u := rebuild_walksSep _ _ t
    refine ⟨p,readSep (v.map Prod.snd),hp,?_,?_⟩
    · rw [← spanSep (x ∘ p),u,span_permD _ _ l,b]
    · change ends v = ends (walksSep r x a) at e
      have z := (congrArg ends u).trans e
      rw [endsSep,endsSep] at z
      exact fun i hi => List.map_inj_left.mp z.symm _ (List.mem_range.mpr hi)
  · rintro ⟨p,g,hp,b,e⟩
    let w := walksSep r (x ∘ p) g
    have h : (w.map Prod.fst).Perm ((walksSep r x a).map Prod.fst) := by
      rw [initSep,initSep,← List.map_map]
      exact (listDrp hp).map x
    obtain ⟨v,l,t⟩ := perm_liftD Prod.fst w _ h
    refine ⟨v,t,?_,by rw [span_permD _ _ l,spanSep,b]⟩
    have u : ends w = ends (walksSep r x a) := by
      rw [endsSep,endsSep]
      exact List.map_congr_left fun i hi => (e i (List.mem_range.mp hi)).symm
    rw [← u]
    exact l.map _
def winsSep (r s : Nat) (x : Nat → Fin n) :=
  (weakSpc r (2*n+s)).filter fun a =>
    (a.all fun t => decide (0<t ∧ t<n)) &&
    (List.finRange n).all fun v => decide (2 ≤ visits (walksSep r x (readSep a)) v)
theorem win_iffSep (x : Nat → Fin n) (a : Block) :
    a ∈ winsSep r s x ↔ a.length = r ∧ a.sum = 2*n+s ∧
      (∀ i, i<r → 0 < readSep a i ∧ readSep a i < n) ∧
      (∀ v, 2 ≤ visits (walksSep r x (readSep a)) v) := by
  simp only [winsSep,List.mem_filter,mem_weakSpc,Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq,List.mem_finRange,true_implies,and_assoc]
  constructor
  · rintro ⟨ha,b,h,t⟩
    refine ⟨ha,b,fun i hi => h _ ?_,t⟩
    rw [← rebuildSep ha]
    rw [read_mapSep _ hi]
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  · rintro ⟨ha,b,h,t⟩
    refine ⟨ha,b,?_,t⟩
    intro y hy
    rw [← rebuildSep ha] at hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact h i (List.mem_range.mp hi)
theorem win_ndSep (r s : Nat) (x : Nat → Fin n) : (winsSep r s x).Nodup := by
  exact (nodup_weakSpc r _).sublist List.filter_sublist
def recoverSep (r : Nat) (x : Nat → Fin n) (p g : Times) :=
  (List.range r).map fun i => (endSep (x ∘ p) g i + inv (x i)).val
theorem recover_eqSep (x : Nat → Fin n) (p a g : Times)
    (b : ∀ i, i<r → a i<n)
    (e : ∀ i, i<r → endSep x a i = endSep (x ∘ p) g i) :
    (List.range r).map a = recoverSep r x p g := by
  apply List.map_congr_left
  intro i hi
  have t := List.mem_range.mp hi
  rw [← e i t,endSep,comm (x i),cancel,Fin.val_ofNat,Nat.mod_eq_of_lt (b i t)]
theorem general_upperSep (x : Nat → Fin n) (hr : 0<r) (hs : s<n) :
    (winsSep r s x).length ≤ factorial r * chooseSpc (s+r-1) (r-1) := by
  let F := fun p => (weakSpc r s).map (fun l => recoverSep r x p (readSep l))
  have size (ps : List Times) :
      (ps.flatMap F).length = ps.length * chooseSpc (s+r-1) (r-1) := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul]
      simp [F,count_weakSpc r s hr,Nat.add_comm]
  rw [← lengthDrp,← size]
  apply subsetSpc (win_ndSep _ _ _)
  intro a ha
  obtain ⟨sz,m,b,k⟩ := (win_iffSep _ _).mp ha
  obtain ⟨p,g,hp,gap,e⟩ := (matchingSep _ _ ((read_sumSep sz).trans m) hs).mp k
  apply List.mem_flatMap.mpr
  refine ⟨p,(perms_iffDrp _ _).mpr hp,List.mem_map.mpr
    ⟨(List.range r).map g,(mem_weakSpc _ _ _).mpr ⟨by simp,gap⟩,?_⟩⟩
  symm
  refine (rebuildSep sz).symm.trans (recover_eqSep _ _ _ _ (fun i hi => (b i hi).2) ?_)
  intro i hi
  rw [e i hi]
  simp only [endSep,read_mapSep _ hi]
def sortedSep (r s : Nat) (x : Nat → Fin n) :=
  (∀ i, i<r → (x i).val + s < n) ∧
  (∀ i j, i<j → j<r → (x i).val + s < (x j).val)
theorem bounded_gapSep {g : Times} (e : sigma (List.range r) g = s) {i : Nat} (hi : i<r) :
    g i ≤ s := by
  rw [← e]
  exact unit_le_mass _ _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
theorem end_valSep (x : Nat → Fin n) (p g : Times) (h : sortedSep r s x)
    (hp : permDrp r p) (eg : sigma (List.range r) g = s) (i : Nat) (hi : i<r) :
    (endSep (x ∘ p) g i).val = (x (p i)).val + g i := by
  have z := h.1 (p i) ((rangeDrp hp i).mpr hi)
  have b := bounded_gapSep eg hi
  rw [endSep,Function.comp_apply,Fin.val_add,Fin.val_ofNat,Nat.add_mod_mod,Nat.mod_eq_of_lt (by omega)]
theorem recover_endSep (x : Nat → Fin n) (p g : Times) (i : Nat) (hi : i < r) :
    endSep x (readSep (recoverSep r x p g)) i = endSep (x ∘ p) g i := by
  have e (y : Fin n) : Fin.ofNat n y.val = y :=
    Fin.ext (by rw [Fin.val_ofNat,Nat.mod_eq_of_lt y.isLt])
  rw [endSep,recoverSep,read_mapSep _ hi,e,comm,cancel']
theorem recover_partSep (x : Nat → Fin n) (p g : Times) (h : sortedSep r s x)
    (hp : permDrp r p) (eg : sigma (List.range r) g = s) (i : Nat) (hi : i<r) :
    let a := readSep (recoverSep r x p g) i
    a < n ∧ a + (x i).val = (x (p i)).val + g i + n*(if p i < i then 1 else 0) ∧
    (0<a ↔ (if p i = i then 1 else 0) ≤ g i) := by
  have u := (rangeDrp hp i).mpr hi
  have z := h.1 (p i) u
  have b := bounded_gapSep eg hi
  dsimp only
  rw [recoverSep,read_mapSep _ hi,Fin.val_add,end_valSep x p g h hp eg i hi,inv,
    Fin.val_ofNat,Nat.add_mod_mod]
  by_cases lt : p i < i
  · have t := h.2 _ _ lt hi
    rw [ite_eq_left lt,ite_eq_right (show p i ≠ i by omega),Nat.mul_one,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · have w : (x i).val ≤ (x (p i)).val := by
      by_cases v : p i=i
      · rw [v]
        exact Nat.le_refl _
      · have := h.2 i (p i) (by omega) u
        omega
    rw [ite_eq_right lt,Nat.mul_zero,
      show (x (p i)).val + g i + (n-(x i).val) = ((x (p i)).val + g i - (x i).val)+n by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    by_cases v : p i=i
    · rw [ite_eq_left v,v]
      omega
    · have := h.2 i (p i) (by omega) u
      rw [ite_eq_right v]
      omega
theorem sigma_addSep (l : Block) (a b : Times) :
    sigma l (fun i => a i + b i) = sigma l a + sigma l b := by
  induction l with
  | nil => simp [sigma]
  | cons i l ih =>
    simp only [sigma,List.map_cons,List.sum_cons] at ih ⊢
    omega
theorem recover_sumSep (x : Nat → Fin n) (p g : Times) (h : sortedSep r s x)
    (hp : permDrp r p) (eg : sigma (List.range r) g = s) :
    (recoverSep r x p g).sum = n*dropsDrp r p+s := by
  let a := readSep (recoverSep r x p g)
  let y : Times := fun i => (x i).val
  have t := time_weight y _ _ (listDrp hp)
  rw [List.map_map] at t
  change sigma (List.range r) (y ∘ p) = sigma (List.range r) y at t
  have b : sigma (List.range r) a = (recoverSep r x p g).sum :=
    read_sumSep (by simp [recoverSep])
  have e : sigma (List.range r) (fun i => a i + y i) =
      sigma (List.range r) (fun i => ((y ∘ p) i + g i) + n*(if p i < i then 1 else 0)) :=
    congrArg List.sum (List.map_congr_left fun i hi =>
      (recover_partSep x p g h hp eg i (List.mem_range.mp hi)).2.1)
  rw [sigma_addSep,sigma_addSep,sigma_addSep,sigma_mul,b,t,eg] at e
  unfold dropsDrp
  omega
theorem recover_winSep (x : Nat → Fin n) (p g : Times) (h : sortedSep r s x)
    (hp : permDrp r p) (eg : sigma (List.range r) g = s) (hs : s<n) :
    recoverSep r x p g ∈ winsSep r s x ↔
      dropsDrp r p = 2 ∧ ∀ i, i<r → (if p i = i then 1 else 0) ≤ g i := by
  rw [win_iffSep,recover_sumSep x p g h hp eg]
  have sz : (recoverSep r x p g).length = r := by simp [recoverSep]
  have z := recover_partSep x p g h hp eg
  constructor
  · rintro ⟨_,m,b,_⟩
    have v := Nat.add_right_cancel m
    rw [Nat.mul_comm 2] at v
    exact ⟨Nat.eq_of_mul_eq_mul_left (by omega) v,fun i hi =>
      (z i hi).2.2.mp (b i hi).1⟩
  · rintro ⟨e,b⟩
    have u : n*dropsDrp r p+s = 2*n+s := by rw [e,Nat.mul_comm]
    refine ⟨sz,u,fun i hi => ⟨(z i hi).2.2.mpr (b i hi),(z i hi).1⟩,?_⟩
    exact (matchingSep _ _ ((read_sumSep sz).trans ((recover_sumSep x p g h hp eg).trans u)) hs).mpr
      ⟨p,g,hp,eg,recover_endSep x p g⟩
theorem recover_injSep (x : Nat → Fin n) (h : sortedSep r s x)
    {p q g t : Times} (hp : permDrp r p) (hq : permDrp r q)
    (eg : sigma (List.range r) g = s) (et : sigma (List.range r) t = s)
    (e : recoverSep r x p g = recoverSep r x q t) :
    p = q ∧ ∀ i, i<r → g i = t i := by
  have eq (i) (hi : i<r) : p i = q i ∧ g i = t i := by
    have b := recover_endSep x p g i hi
    rw [e,recover_endSep x q t i hi] at b
    have c := congrArg Fin.val b
    rw [end_valSep x p g h hp eg i hi,end_valSep x q t h hq et i hi] at c
    have f := bounded_gapSep eg hi
    have u := bounded_gapSep et hi
    have l : p i = q i := by
      have := fun k : p i < q i => h.2 _ _ k ((rangeDrp hq i).mpr hi)
      have := fun k : q i < p i => h.2 _ _ k ((rangeDrp hp i).mpr hi)
      omega
    rw [l] at c
    exact ⟨l,by omega⟩
  refine ⟨?_,fun i hi => (eq i hi).2⟩
  funext i
  by_cases hi : i<r
  · exact (eq i hi).1
  · rw [hp.1 i (by omega),hq.1 i (by omega)]
def addFixSep (p : Times) (a : Block) (i : Nat) :=
  readSep a i + (if p i = i then 1 else 0)
theorem addFix_sumSep (p : Times) {a : Block} (m : a ∈ weakSpc r (s-fixDrp r p))
    (b : fixDrp r p ≤ s) : sigma (List.range r) (addFixSep p a) = s := by
  obtain ⟨sz,u⟩ := (mem_weakSpc _ _ _).mp m
  unfold addFixSep
  rw [sigma_addSep,read_sumSep sz,u]
  exact Nat.sub_add_cancel b
theorem subFixSep (p g : Times) (e : sigma (List.range r) g = s)
    (b : ∀ i, i<r → (if p i = i then 1 else 0) ≤ g i) :
    fixDrp r p ≤ s ∧ ∃ a ∈ weakSpc r (s-fixDrp r p), ∀ i, i<r → addFixSep p a i = g i := by
  let f : Times := fun i => if p i = i then 1 else 0
  let t : Times := fun i => g i - f i
  have q (i) (hi : i<r) : t i + f i = g i := Nat.sub_add_cancel (b i hi)
  have z : sigma (List.range r) t + fixDrp r p = s := by
    change sigma (List.range r) t + sigma (List.range r) f = s
    rw [← sigma_addSep,← e]
    exact congrArg List.sum (List.map_congr_left fun i hi => q i (List.mem_range.mp hi))
  refine ⟨by omega,(List.range r).map t,(mem_weakSpc _ _ _).mpr ⟨by simp,?_⟩,?_⟩
  · change sigma (List.range r) t = _
    omega
  · intro i hi
    rw [addFixSep,read_mapSep _ hi]
    exact q i hi
def fiberSep (r s : Nat) (x : Nat → Fin n) (p : Times) : List Block :=
  if dropsDrp r p = 2 ∧ fixDrp r p ≤ s then
    (weakSpc r (s-fixDrp r p)).map (fun a => recoverSep r x p (addFixSep p a))
  else []
theorem mem_fiberSep (x : Nat → Fin n) (p : Times) (a : Block) :
    a ∈ fiberSep r s x p ↔
      (dropsDrp r p = 2 ∧ fixDrp r p ≤ s) ∧
      ∃ b ∈ weakSpc r (s-fixDrp r p), recoverSep r x p (addFixSep p b) = a := by
  unfold fiberSep
  split
  · rename_i e
    rw [List.mem_map,and_iff_right e]
  · rename_i e
    simp only [List.not_mem_nil,e,false_and]
theorem fibers_winSep (x : Nat → Fin n) (h : sortedSep r s x) (hs : s<n) (a : Block) :
    a ∈ (permsDrp r).flatMap (fiberSep r s x) ↔ a ∈ winsSep r s x := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨p,hp,j⟩
    obtain ⟨⟨d,b⟩,t,m,rfl⟩ := (mem_fiberSep _ _ _).mp j
    apply (recover_winSep _ _ _ h ((perms_iffDrp _ _).mp hp) (addFix_sumSep p m b) hs).mpr
    exact ⟨d,fun i _ => Nat.le_add_left _ _⟩
  · intro ha
    obtain ⟨sz,m,b,k⟩ := (win_iffSep _ _).mp ha
    obtain ⟨p,g,hp,gap,e⟩ := (matchingSep _ _ ((read_sumSep sz).trans m) hs).mp k
    have u := (rebuildSep sz).symm.trans (recover_eqSep x p _ g (fun i hi => (b i hi).2) e)
    have w := (recover_winSep _ _ _ h hp gap hs).mp (u ▸ ha)
    obtain ⟨z,t,mt,et⟩ := subFixSep p g gap w.2
    refine ⟨p,(perms_iffDrp _ _).mpr hp,(mem_fiberSep _ _ _).mpr ⟨⟨w.1,z⟩,t,mt,?_⟩⟩
    refine Eq.trans ?_ u.symm
    apply List.map_congr_left
    intro i hi
    simp only [endSep,et i (List.mem_range.mp hi)]
theorem fibers_ndSep (x : Nat → Fin n) (h : sortedSep r s x) :
    ((permsDrp r).flatMap (fiberSep r s x)).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro p hp
    have q := (perms_iffDrp _ _).mp hp
    unfold fiberSep
    split
    · rename_i b
      apply nodupMapSpc _ (nodup_weakSpc _ _)
      intro a ha c hc e
      have u := recover_injSep x h q q (addFix_sumSep p ha b.2) (addFix_sumSep p hc b.2) e
      apply eq_readSep ((mem_weakSpc _ _ _).mp ha).1 ((mem_weakSpc _ _ _).mp hc).1
      exact fun i hi => Nat.add_right_cancel (u.2 i hi)
    · exact List.nodup_nil
  · apply List.Pairwise.imp_of_mem _ (nodupDrp r)
    intro p q hp hq ne a ha b hb eq
    obtain ⟨u,t,mt,rfl⟩ := (mem_fiberSep _ _ _).mp ha
    obtain ⟨v,l,ml,rfl⟩ := (mem_fiberSep _ _ _).mp hb
    exact ne (recover_injSep x h ((perms_iffDrp _ _).mp hp) ((perms_iffDrp _ _).mp hq)
      (addFix_sumSep p mt u.2) (addFix_sumSep q ml v.2) eq).1
theorem sorted_countSep (x : Nat → Fin n) (hr : 0<r) (hs : s<n) (h : sortedSep r s x) :
    (winsSep r s x).length = sumDrp chooseSpc r s := by
  have u := (List.perm_ext_iff_of_nodup (fibers_ndSep x h) (win_ndSep r s x)).mpr
    (fibers_winSep x h hs)
  rw [← u.length_eq,List.length_flatMap,sumDrp,sigma]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  unfold fiberSep
  split <;> simp [count_weakSpc r _ hr]
theorem visits_relabelSep (w v : Walks n) (q : w.Perm v) : visits w = visits v := by
  apply same_flow _ _ (by rw [visits_mass,visits_mass,span_permD _ _ q])
  intro y
  rw [visits_flow,visits_flow,ticks_perm (q.map Prod.fst)]
  unfold ends
  rw [ticks_perm (q.map _)]
def relabelSep (r : Nat) (p : Times) (a : Block) := (List.range r).map (readSep a ∘ p)
theorem relabel_injSep {p : Times} (hp : permDrp r p) {a b : Block}
    (ha : a.length = r) (hb : b.length = r) (e : relabelSep r p a = relabelSep r p b) :
    a = b := by
  apply eq_readSep ha hb
  intro i hi
  obtain ⟨j,rfl⟩ := hp.2.2 i
  exact List.map_inj_left.mp e _ (List.mem_range.mpr ((rangeDrp hp j).mp hi))
theorem relabel_winSep (x y : Nat → Fin n) {p : Times} (hp : permDrp r p)
    (u : (List.range r).map (x ∘ p) = (List.range r).map y)
    {a : Block} (ha : a ∈ winsSep r s x) : relabelSep r p a ∈ winsSep r s y := by
  obtain ⟨sz,b,m,k⟩ := (win_iffSep _ _).mp ha
  have g : (relabelSep r p a).Perm a := by
    have q := (listDrp hp).map (readSep a)
    rw [List.map_map,rebuildSep sz] at q
    exact q
  rw [win_iffSep]
  refine ⟨g.length_eq.trans sz,?_,?_,?_⟩
  · have e := time_weight id _ _ g
    simpa only [List.map_id,b] using e
  · intro i hi
    rw [relabelSep,read_mapSep _ hi]
    exact m _ ((rangeDrp hp i).mpr hi)
  · have q : (walksSep r y (readSep (relabelSep r p a))).Perm (walksSep r x (readSep a)) := by
      have t := (listDrp hp).map (fun i => (x i,readSep a i))
      rw [List.map_map] at t
      refine List.Perm.trans (List.Perm.of_eq ?_) t
      apply List.map_congr_left
      intro i hi
      simp only [Function.comp_apply,relabelSep,read_mapSep _ (List.mem_range.mp hi),
        ← List.map_inj_left.mp u i hi]
    rw [visits_relabelSep _ _ q]
    exact k
theorem perm_leSep (x y : Nat → Fin n)
    (h : ((List.range r).map x).Perm ((List.range r).map y)) :
    (winsSep r s x).length ≤ (winsSep r s y).length := by
  obtain ⟨l,q,t⟩ := perm_liftD x _ _ h
  obtain ⟨p,hp,e⟩ := perm_readSep q
  rw [← e,List.map_map] at t
  have nd : ((winsSep r s x).map (relabelSep r p)).Nodup := by
    apply nodupMapSpc _ (win_ndSep _ _ _)
    exact fun _ h₁ _ h₂ => relabel_injSep hp ((win_iffSep _ _).mp h₁).1 ((win_iffSep _ _).mp h₂).1
  rw [← List.length_map (relabelSep r p) (as:=winsSep r s x)]
  apply subsetSpc nd
  intro b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact relabel_winSep x y hp t ha
theorem perm_countSep (x y : Nat → Fin n)
    (h : ((List.range r).map x).Perm ((List.range r).map y)) :
    (winsSep r s x).length = (winsSep r s y).length := by
  exact Nat.le_antisymm (perm_leSep x y h) (perm_leSep y x h.symm)
theorem sorted_of_pairwiseSep (a : Block) (sz : a.length = r)
    (b : ∀ x ∈ a, x+s < n) (p : a.Pairwise (fun x y => x+s<y)) :
    sortedSep r s (startsSep n a) := by
  have t (i : Nat) (hi : i<r) : (startsSep n a i).val = a[i]'(by omega) := by
    have z := b _ (List.getElem_mem (l:=a) (n:=i) (by omega))
    simp only [startsSep,readSep,List.getElem?_eq_getElem (show i<a.length by omega),
      Option.getD_some,Fin.val_ofNat,Nat.mod_eq_of_lt (show a[i]'(by omega)<n by omega)]
  constructor
  · intro i hi
    rw [t i hi]
    exact b _ (List.getElem_mem _)
  · intro i j lt hj
    rw [t i (by omega),t j hj]
    exact List.pairwise_iff_getElem.mp p i j _ _ lt
theorem ordered_countSep (a b : Block) (hr : 0<r) (hs : s<n)
    (q : a.Perm b) (sz : b.length = r) (z : ∀ x ∈ b, x+s<n)
    (p : b.Pairwise (fun x y => x+s<y)) :
    (winsSep r s (startsSep n a)).length = sumDrp chooseSpc r s := by
  have f := q.map (Fin.ofNat n)
  have h (l : Block) (hl : l.length = r) :
      (List.range r).map (startsSep n l) = l.map (Fin.ofNat n) := by
    have t := congrArg (List.map (Fin.ofNat n)) (rebuildSep hl)
    rw [List.map_map] at t
    exact t
  rw [← h _ (q.length_eq.trans sz),← h _ sz] at f
  exact (perm_countSep _ _ f).trans (sorted_countSep _ hr hs (sorted_of_pairwiseSep b sz z p))
theorem exact_countSep (a : Block) (hr : 0<r) (hs : s<n) (ha : a ∈ startsSpc n r s) :
    (winsSep r s (startsSep n a)).length = sumDrp chooseSpc r s := by
  obtain ⟨u,v,rfl,q,sz,z,p⟩ := (mem_startsSpc n r s a hr).mp ha
  exact ordered_countSep _ _ hr hs (q.cons 0) sz z p
end Circle
namespace Circle
def binomialAvg (bin : Nat → Nat → Nat) :=
  ∀ n k, factorial k * bin n k = fallSpc n k
def closeAvg (x y e : Nat) := x ≤ y+e ∧ y ≤ x+e
theorem enlargeAvg {x y e f : Nat} (h : closeAvg x y e) (m : e ≤ f) : closeAvg x y f := by
  unfold closeAvg at *
  omega
theorem scaleAvg {x y e : Nat} (h : closeAvg x y e) (k : Nat) :
    closeAvg (k*x) (k*y) (k*e) := by
  simp only [closeAvg, ← Nat.mul_add]
  exact ⟨Nat.mul_le_mul_left k h.1,Nat.mul_le_mul_left k h.2⟩
theorem chainAvg {x y z e f : Nat} (h : closeAvg x y e) (g : closeAvg y z f) :
    closeAvg x z (e+f) := by
  unfold closeAvg at *
  omega
theorem factorial_posAvg (k : Nat) : 0 < factorial k := by
  induction k with
  | zero => exact Nat.succ_pos _
  | succ k ih => rw [factorial]; exact Nat.mul_pos (Nat.succ_pos _) ih
theorem fall_posAvg (n k : Nat) (le : k ≤ n) : 0 < fallSpc n k := by
  induction k with
  | zero => exact Nat.succ_pos _
  | succ k ih => rw [fallSpc]; exact Nat.mul_pos (by omega) (ih (by omega))
theorem bin_posAvg {bin : Nat → Nat → Nat} (h : binomialAvg bin) (n k : Nat) (le : k ≤ n) :
    0 < bin n k := by
  have u := fall_posAvg n k le
  rw [← h] at u
  exact Nat.pos_of_mul_pos_left u
theorem fall_stepAvg (n k : Nat) : fallSpc (n+1) (k+1) = (n+1)*fallSpc n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fallSpc,ih,fallSpc,Nat.succ_sub_succ_eq_sub]
    ac_rfl
theorem bin_oneAvg {bin : Nat → Nat → Nat} (h : binomialAvg bin) (r : Nat) (hr : 0 < r) :
    bin (1+r-1) (r-1) = r := by
  have diag (k) : fallSpc k k = factorial k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [fall_stepAvg,ih,factorial]
  cases r with
  | zero => contradiction
  | succ k =>
    apply Nat.eq_of_mul_eq_mul_left (factorial_posAvg _)
    rw [h, show 1+(k+1)-1=k+1 by omega, Nat.add_sub_cancel]
    have e := diag (k+1)
    rw [fallSpc,show k+1-k=1 by omega,Nat.one_mul,factorial,Nat.mul_comm] at e
    exact e
theorem near_fallAvg (x y m D k : Nat) (u : x ≤ m) (v : y ≤ m)
    (t : ∀ i, i < k → closeAvg (x-i) y D) :
    closeAvg (m*fallSpc x k) (m*y^k) (k*D*m^k) := by
  induction k with
  | zero => simp [fallSpc, closeAvg]
  | succ k ih =>
    have a := scaleAvg (ih (fun i h => t i (by omega))) (x-k)
    have b := scaleAvg (t k (by omega)) (m*y^k)
    have p := Nat.mul_le_mul_right (k*D*m^k) (show x-k ≤ m by omega)
    have q := Nat.mul_le_mul_right D (Nat.mul_le_mul_left m (Nat.pow_le_pow_left v k))
    rw [fallSpc, Nat.pow_succ, Nat.pow_succ]
    unfold closeAvg at *
    grind
def densityAvg (r : Nat) := 2^(r-1)-r
theorem density_posAvg (r : Nat) (hr : 3 ≤ r) : 0 < densityAvg r := by
  have e (k : Nat) : k+3 < 2^(k+2) := by
    induction k with
    | zero => decide
    | succ k ih => rw [show k.succ+2=k+2+1 by omega,Nat.pow_succ]; omega
  have z := e (r-3)
  rw [show r-3+2=r-1 by omega] at z
  unfold densityAvg
  omega
def coeffAvg (r : Nat) := (r-1)*r*3^(r-1)
def errorAvg (r n s : Nat) := coeffAvg r*(s+1)*n^(r-1)
theorem near_binAvg {bin : Nat → Nat → Nat} (h : binomialAvg bin) (r n s x y : Nat)
    (u : x ≤ 3*n) (v : y ≤ 3*n)
    (t : ∀ i, i < r-1 → closeAvg (x-i) y (r*(s+1))) :
    closeAvg (n*(factorial (r-1)*bin x (r-1))) (n*y^(r-1)) (errorAvg r n s) := by
  rw [h]
  have a := near_fallAvg x y (3*n) (r*(s+1)) (r-1) u v t
  rw [Nat.mul_pow, show (r-1)*(r*(s+1))*(3^(r-1)*n^(r-1)) = errorAvg r n s by
    unfold errorAvg coeffAvg; ac_rfl] at a
  simp only [Nat.mul_assoc,closeAvg] at a
  unfold closeAvg
  omega
def listsCoeffAvg (bin : Nat → Nat → Nat) (r : Nat) :=
  (1 + r + bin r 2) * coeffAvg r
theorem list_estimateAvg {bin : Nat → Nat → Nat} (h : binomialAvg bin)
    (r n s L : Nat) (hr : 3 ≤ r) (hs : s < n)
    (count : L + r*bin (n+s) (r-1) =
      bin (2*n+s-1) (r-1) + bin r 2 * bin (s+1) (r-1)) :
    closeAvg (n*(factorial (r-1)*L)) (n*(densityAvg r*n^(r-1)))
      (listsCoeffAvg bin r * (s+1) * n^(r-1)) := by
  have d := Nat.le_mul_of_pos_left s (show 0 < r by omega)
  have z : r*(s+1) = r*s+r := by grind
  have a := near_binAvg h r n s (2*n+s-1) (2*n) (by omega) (by omega)
    (by intro i hi; unfold closeAvg; omega)
  have b := scaleAvg (near_binAvg h r n s (n+s) n (by omega) (by omega)
    (by intro i hi; unfold closeAvg; omega)) r
  have c := scaleAvg (near_binAvg h r n s (s+1) 0 (by omega) (by omega)
    (by intro i hi; unfold closeAvg; omega)) (bin r 2)
  rw [Nat.mul_pow] at a
  rw [Nat.zero_pow (show 0 < r-1 by omega), Nat.mul_zero, Nat.mul_zero] at c
  have l := density_posAvg r hr
  have eq : 2^(r-1) = densityAvg r+r := by unfold densityAvg at *; omega
  rw [eq] at a
  have u := congrArg (fun t => n*(factorial (r-1)*t)) count
  rw [show listsCoeffAvg bin r * (s+1) * n^(r-1) =
      (1+r+bin r 2)*errorAvg r n s by unfold errorAvg listsCoeffAvg; ac_rfl]
  unfold closeAvg at *
  grind
def spacedAvg (bin : Nat → Nat → Nat) (r n s : Nat) :=
  factorial (r-1)*bin (n-r*s-1) (r-1)
theorem spaced_estimateAvg {bin : Nat → Nat → Nat} (h : binomialAvg bin)
    (r n s : Nat) (hr : 3 ≤ r) :
    spacedAvg bin r n s ≤ n^(r-1) ∧
    closeAvg (n*spacedAvg bin r n s) (n*n^(r-1)) (errorAvg r n s) := by
  constructor
  · unfold spacedAvg
    rw [h]
    have b (k : Nat) : fallSpc (n-r*s-1) k ≤ n^k := by
      induction k with
      | zero => exact Nat.le_refl _
      | succ k ih =>
        rw [fallSpc,Nat.pow_succ,Nat.mul_comm (n^k)]
        exact Nat.mul_le_mul (by omega) ih
    exact b _
  · exact near_binAvg h r n s (n-r*s-1) n (by omega) (by omega) (by
      intro i hi
      rw [Nat.mul_add,Nat.mul_one]
      unfold closeAvg
      omega)
theorem clearAvg {x y k n r s : Nat} (hr : 2 ≤ r) (hn : 0 < n)
    (h : closeAvg (n*x) (n*y) (k*(s+1)*n^(r-1))) :
    closeAvg x y (k*(s+1)*n^(r-2)) := by
  rw [show r-1=r-2+1 by omega,Nat.pow_succ,← Nat.mul_assoc,
    Nat.mul_comm _ n] at h
  unfold closeAvg at h
  rw [← Nat.mul_add,← Nat.mul_add] at h
  exact ⟨Nat.le_of_mul_le_mul_left h.1 hn,Nat.le_of_mul_le_mul_left h.2 hn⟩
theorem spaced_zeroAvg {bin : Nat → Nat → Nat} (h : binomialAvg bin)
    (r n s : Nat) (hr : 3 ≤ r) (low : n < r*(s+1)) : spacedAvg bin r n s = 0 := by
  unfold spacedAvg
  rw [h,show r-1=r-2+1 by omega,fallSpc]
  rw [Nat.mul_add,Nat.mul_one] at low
  rw [show n-r*s-1-(r-2)=0 by omega,Nat.zero_mul]
theorem sum_estimateAvg {bin : Nat → Nat → Nat} (h : binomialAvg bin)
    (r n s A C T : Nat) (hr : 3 ≤ r) (ub : A ≤ factorial r*C)
    (lo : spacedAvg bin r n s * A ≤ T)
    (hi : T ≤ spacedAvg bin r n s * A +
      (n^(r-1)-spacedAvg bin r n s)*factorial r*C) :
    closeAvg (n*T) (n*(A*n^(r-1))) (factorial r*coeffAvg r*(s+1)*C*n^(r-1)) := by
  obtain ⟨le,e⟩ := spaced_estimateAvg h r n s hr
  have u := Nat.mul_le_mul_left n lo
  have v := Nat.mul_le_mul_left n hi
  have w := Nat.mul_le_mul_left n (Nat.mul_le_mul_left A le)
  have a := scaleAvg e A
  have b := Nat.mul_le_mul_right (errorAvg r n s) ub
  have g : n*(n^(r-1)-spacedAvg bin r n s) ≤ errorAvg r n s := by
    rw [Nat.mul_sub]
    unfold closeAvg at e
    omega
  have c := Nat.mul_le_mul_right (factorial r*C) g
  rw [show factorial r*coeffAvg r*(s+1)*C*n^(r-1) = factorial r*C*errorAvg r n s by
    unfold errorAvg; ac_rfl]
  unfold closeAvg at *
  grind
def rareCoeffAvg (r : Nat) := factorial (r-1)*2^r*3
theorem rare_estimateAvg (r n s L D C : Nat) (hr : 3 ≤ r) (e : D ≤ L)
    (rare : D ≤ 2^r * (3*(s+1)) * n^(r-2)) :
    closeAvg (n*((L-D)*(factorial (r-1)*C))) (n*(L*(factorial (r-1)*C)))
      (rareCoeffAvg r*(s+1)*C*n^(r-1)) := by
  have a := Nat.mul_le_mul_left n (Nat.mul_le_mul_right (factorial (r-1)*C) rare)
  have b := congrArg (fun x => n*(x*(factorial (r-1)*C))) (Nat.sub_add_cancel e)
  rw [show n^(r-1)=n^(r-2)*n by rw [← Nat.pow_succ,show (r-2).succ=r-1 by omega]]
  unfold rareCoeffAvg closeAvg
  grind
def rateAvg (n s K x y a b : Nat) :=
  0 < n ∧ 0 < y ∧ 0 < b ∧ closeAvg (n*(x*b)) (n*(y*a)) (K*(s+1)*y*b)
def leadingAvg (n s C V E x a : Nat) :=
  closeAvg (n*x) (n*(a*V)) (E*(s+1)*C*V)
theorem weakenAvg {n s C V E F x a : Nat} (h : leadingAvg n s C V E x a) (k : E ≤ F) :
    leadingAvg n s C V F x a :=
  enlargeAvg h (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ k)))
theorem divisorAvg {n s C V E y b : Nat} (hn : 2*E*(s+1) < n)
    (hc : 0 < C) (hv : 0 < V) (hb : C ≤ b) (g : leadingAvg n s C V E y b) :
    0 < y ∧ C*V ≤ 2*y := by
  have cd := Nat.mul_pos hc hv
  have u := Nat.mul_lt_mul_of_pos_right hn cd
  have v := Nat.mul_le_mul_left n (Nat.mul_le_mul_right V hb)
  have gate : n*(C*V) ≤ n*(2*y) := by
    unfold leadingAvg closeAvg at g
    grind
  have q := Nat.le_of_mul_le_mul_left gate (by omega)
  omega
theorem divideAvg {n s C V E x y a b J : Nat} (hn : 2*E*(s+1) < n)
    (hc : 0 < C) (hv : 0 < V) (hb : C ≤ b) (ha : a ≤ J*C)
    (f : leadingAvg n s C V E x a) (g : leadingAvg n s C V E y b) :
    rateAvg n s (2*(1+J)*E) x y a b := by
  obtain ⟨hy,d⟩ := divisorAvg hn hc hv hb g
  refine ⟨by omega,hy,by omega,?_⟩
  have u := scaleAvg f b
  have v := scaleAvg g a
  have bound := Nat.mul_le_mul_left (E*(s+1))
    (Nat.mul_le_mul d (Nat.add_le_add_left (Nat.le_trans ha (Nat.mul_le_mul_left J hb)) b))
  unfold closeAvg at *
  grind
def compositionAvg (bin : Nat → Nat → Nat) (r s : Nat) := bin (s+r-1) (r-1)
def typicalAvg (bin : Nat → Nat → Nat) (r s : Nat) :=
  factorial (r-1)*compositionAvg bin r s
def commonAvg (bin : Nat → Nat → Nat) (r : Nat) :=
  listsCoeffAvg bin r + rareCoeffAvg r + factorial r * coeffAvg r
def factorAvg (r : Nat) := factorial r + densityAvg r + 1
def constantAvg (bin : Nat → Nat → Nat) (r : Nat) :=
  2*(1+factorAvg r)*commonAvg bin r
def finiteAvg (bin : Nat → Nat → Nat) (r n s L D A T : Nat) :=
  L + r*bin (n+s) (r-1) = bin (2*n+s-1) (r-1) + bin r 2 * bin (s+1) (r-1) ∧
  D ≤ L ∧ D ≤ 2^r * (3*(s+1)) * n^(r-2) ∧
  compositionAvg bin r s ≤ A ∧ A ≤ factorial r*compositionAvg bin r s ∧
  spacedAvg bin r n s * A ≤ T ∧
  T ≤ spacedAvg bin r n s * A +
    (n^(r-1)-spacedAvg bin r n s)*factorial r*compositionAvg bin r s
theorem finite_estimatesAvg {bin : Nat → Nat → Nat} (h : binomialAvg bin)
    {r n s L D A T : Nat} (hr : 3 ≤ r) (hs : s < n) (f : finiteAvg bin r n s L D A T) :
    let C := compositionAvg bin r s
    let N := typicalAvg bin r s
    let R := leadingAvg n s C (n^(r-1)) (commonAvg bin r)
    R (L*N) (densityAvg r*C) ∧ R ((L-D)*N) (densityAvg r*C) ∧ R T A := by
  obtain ⟨count,le,rare,_,ub,lo,hi⟩ := f
  let C := compositionAvg bin r s
  let N := typicalAvg bin r s
  have a : leadingAvg n s C (n^(r-1)) (listsCoeffAvg bin r) (L*N) (densityAvg r*C) := by
    have g := scaleAvg (list_estimateAvg h r n s L hr hs count) C
    unfold leadingAvg
    rw [show n*(L*N) = C*(n*(factorial (r-1)*L)) by unfold N typicalAvg C; ac_rfl,
      show n*(densityAvg r*C*n^(r-1)) = C*(n*(densityAvg r*n^(r-1))) by ac_rfl,
      show listsCoeffAvg bin r * (s+1) * C * n^(r-1) =
         C*(listsCoeffAvg bin r * (s+1) * n^(r-1)) by ac_rfl]
    exact g
  have b : leadingAvg n s C (n^(r-1)) (listsCoeffAvg bin r+rareCoeffAvg r)
      ((L-D)*N) (densityAvg r*C) := by
    have g := rare_estimateAvg r n s L D C hr le rare
    unfold leadingAvg
    rw [Nat.add_comm (listsCoeffAvg bin r),Nat.add_mul,Nat.add_mul,Nat.add_mul]
    exact chainAvg g a
  have c : leadingAvg n s C (n^(r-1)) (factorial r*coeffAvg r) T A :=
    sum_estimateAvg h r n s A C T hr ub lo hi
  exact ⟨weakenAvg a (by unfold commonAvg; omega),weakenAvg b (by unfold commonAvg; omega),
    weakenAvg c (by unfold commonAvg; omega)⟩
theorem cancelAvg {n s K x y a b m : Nat} (p : rateAvg n s K (x*m) (y*m) a b) :
    rateAvg n s K x y a b := by
  obtain ⟨hn,hy,hb,h⟩ := p
  have hm := Nat.pos_of_mul_pos_left hy
  refine ⟨hn,Nat.pos_of_mul_pos_right hy,hb,?_⟩
  unfold closeAvg at h ⊢
  constructor <;> apply Nat.le_of_mul_le_mul_right _ hm <;> grind
def ratesAvg (bin : Nat → Nat → Nat) (r n s L D A T : Nat) :=
  let N := typicalAvg bin r s
  let HC := densityAvg r*compositionAvg bin r s
  let R := rateAvg n s (constantAvg bin r)
  R (L-D) L 1 1 ∧ R T (L*N) A HC ∧ R ((L-D)*N) T HC A
theorem finite_ratesAvg {bin : Nat → Nat → Nat} (h : binomialAvg bin)
    {r n s L D A T : Nat} (hr : 3 ≤ r) (hs : s < n) (f : finiteAvg bin r n s L D A T)
    (hn : 2*commonAvg bin r*(s+1) < n) :
    ratesAvg bin r n s L D A T := by
  have hc := bin_posAvg h (s+r-1) (r-1) (by omega)
  have hv := Nat.pow_pos (n:=r-1) (show 0 < n by omega)
  have hh := density_posAvg r hr
  obtain ⟨a,b,c⟩ := finite_estimatesAvg h hr hs f
  obtain ⟨_,_,_,lower,upper,_⟩ := f
  let C := compositionAvg bin r s
  have d : C ≤ densityAvg r*C := Nat.le_mul_of_pos_left _ hh
  have u : densityAvg r*C ≤ factorAvg r*C :=
    Nat.mul_le_mul_right _ (by unfold factorAvg; omega)
  have v : A ≤ factorAvg r*C :=
    Nat.le_trans upper (Nat.mul_le_mul_right _ (by unfold factorAvg; omega))
  have q := divideAvg hn hc hv d u b a
  have z : 0 < densityAvg r*C := Nat.mul_pos hh hc
  have p : rateAvg n s (constantAvg bin r) ((L-D)*typicalAvg bin r s)
      (L*typicalAvg bin r s) 1 1 := by
    obtain ⟨x,y,_,w⟩ := q
    refine ⟨x,y,by decide,?_⟩
    unfold closeAvg at w ⊢
    unfold constantAvg
    unfold C at z
    constructor <;> apply Nat.le_of_mul_le_mul_right _ z <;> grind
  exact ⟨cancelAvg p,divideAvg hn hc hv d v c a,divideAvg hn hc hv lower u b c⟩
def eventuallyAvg (P : Nat → Prop) := ∃ i : Nat, ∀ n, i ≤ n → P n
def smallAvg (s : Nat → Nat) := ∀ M : Nat, eventuallyAvg (fun n => M*s n < n)
theorem thresholdAvg {s : Nat → Nat} (sm : smallAvg s) (M : Nat) :
    eventuallyAvg (fun n => M*(s n+1) < n) := by
  obtain ⟨i,h⟩ := sm (2*M)
  refine ⟨i+2*M+1,?_⟩
  intro n hn
  have a : 2*M*s n < n := h n (by omega)
  rw [Nat.mul_assoc] at a
  rw [Nat.mul_add,Nat.mul_one]
  omega
theorem at_infinityAvg {bin : Nat → Nat → Nat} (h : binomialAvg bin) {r : Nat} (hr : 3 ≤ r)
    (s L D A T : Nat → Nat) (sm : smallAvg s)
    (f : eventuallyAvg (fun n => finiteAvg bin r n (s n) (L n) (D n) (A n) (T n))) :
    eventuallyAvg (fun n => ratesAvg bin r n (s n) (L n) (D n) (A n) (T n)) := by
  obtain ⟨i,hi⟩ := f
  obtain ⟨j,hj⟩ := thresholdAvg sm (2*commonAvg bin r)
  obtain ⟨k,hk⟩ := sm 1
  refine ⟨i+j+k,?_⟩
  intro n hn
  have u : 1*s n < n := hk n (by omega)
  rw [Nat.one_mul] at u
  exact finite_ratesAvg h hr u (hi n (by omega)) (hj n (by omega))
def tendsAvg (x y a b : Nat → Nat) :=
  ∀ M : Nat, eventuallyAvg fun n => 0 < y n ∧ 0 < b n ∧
    M*(x n*b n) < M*(y n*a n)+y n*b n ∧
    M*(y n*a n) < M*(x n*b n)+y n*b n
theorem tends_rateAvg {s x y a b : Nat → Nat} {K : Nat} (sm : smallAvg s)
    (p : eventuallyAvg (fun n => rateAvg n (s n) K (x n) (y n) (a n) (b n))) :
    tendsAvg x y a b := by
  intro M
  obtain ⟨i,hi⟩ := p
  obtain ⟨j,hj⟩ := thresholdAvg sm (M*K)
  refine ⟨i+j,?_⟩
  intro n hn
  obtain ⟨_,y0,b0,d⟩ := hi n (by omega)
  have u := scaleAvg d M
  have v := Nat.mul_lt_mul_of_pos_right (hj n (by omega)) (Nat.mul_pos y0 b0)
  refine ⟨y0,b0,?_⟩
  unfold closeAvg at u
  constructor <;> apply Nat.lt_of_mul_lt_mul_left (a:=n) <;> grind
theorem constant_smallAvg (s : Nat) : smallAvg (fun _ => s) :=
  fun M => ⟨M*s+1,fun _ h => h⟩
theorem target_cancelAvg {n s K x y a b m : Nat}
    (p : rateAvg n s K x y (a*m) (b*m)) : rateAvg n s K x y a b := by
  obtain ⟨hn,hy,hb,h⟩ := p
  have hm := Nat.pos_of_mul_pos_left hb
  refine ⟨hn,hy,Nat.pos_of_mul_pos_right hb,?_⟩
  unfold closeAvg at h ⊢
  constructor <;> apply Nat.le_of_mul_le_mul_right _ hm <;> grind
theorem one_ratesAvg {bin : Nat → Nat → Nat} (h : binomialAvg bin) {r : Nat} (hr : 4 ≤ r)
    {L D T : Nat → Nat}
    (f : eventuallyAvg (fun n => finiteAvg bin r n 1 (L n) (D n) (r*(3*densityAvg r-r)) (T n))) :
    eventuallyAvg fun n =>
      rateAvg n 1 (constantAvg bin r) (T n) (L n*typicalAvg bin r 1)
        (3*densityAvg r-r) (densityAvg r) ∧
      rateAvg n 1 (constantAvg bin r) ((L n-D n)*typicalAvg bin r 1) (T n)
        (densityAvg r) (3*densityAvg r-r) := by
  obtain ⟨i,hi⟩ := at_infinityAvg h (show 3 ≤ r by omega) _ L D
    (fun _ => r*(3*densityAvg r-r)) T (constant_smallAvg 1) f
  refine ⟨i,?_⟩
  intro n hn
  obtain ⟨_,u,v⟩ := hi n hn
  have q : compositionAvg bin r 1 = r := bin_oneAvg h r (by omega)
  rw [q,Nat.mul_comm r] at u v
  exact ⟨target_cancelAvg u,target_cancelAvg v⟩
theorem mean_oneAvg {bin : Nat → Nat → Nat} (h : binomialAvg bin) {r : Nat} (hr : 4 ≤ r)
    (L D T : Nat → Nat)
    (f : eventuallyAvg (fun n => finiteAvg bin r n 1 (L n) (D n) (r*(3*densityAvg r-r)) (T n))) :
    tendsAvg T (fun n => L n*typicalAvg bin r 1) (fun _ => 3*densityAvg r-r)
      (fun _ => densityAvg r) := by
  obtain ⟨i,hi⟩ := one_ratesAvg h hr f
  exact tends_rateAvg (K:=constantAvg bin r) (constant_smallAvg 1) ⟨i,fun n hn => (hi n hn).1⟩
theorem half_complementAvg {n s K x y : Nat} (p : rateAvg n s K x y 1 2)
    (le : x ≤ y) : rateAvg n s K (y-x) y 1 2 := by
  obtain ⟨hn,hy,hb,g⟩ := p
  refine ⟨hn,hy,hb,?_⟩
  have e := congrArg (fun a => n*(a*2)) (Nat.sub_add_cancel le)
  unfold closeAvg at g ⊢
  grind
theorem half_fourAvg {bin : Nat → Nat → Nat} (h : binomialAvg bin)
    (L D T : Nat → Nat)
    (f : eventuallyAvg (fun n => finiteAvg bin 4 n 1 (L n) (D n) 32 (T n)))
    (le : eventuallyAvg (fun n => (L n-D n)*typicalAvg bin 4 1 ≤ T n)) :
    tendsAvg (fun n => T n-(L n-D n)*typicalAvg bin 4 1) T (fun _ => 1) (fun _ => 2) := by
  obtain ⟨i,hi⟩ := one_ratesAvg h (r:=4) (L:=L) (D:=D) (T:=T) (by decide) f
  obtain ⟨j,hj⟩ := le
  apply tends_rateAvg (K:=constantAvg bin 4) (constant_smallAvg 1)
  refine ⟨i+j,?_⟩
  intro n hn
  have p := (hi n (by omega)).2
  exact half_complementAvg (target_cancelAvg (m:=4) p) (hj n (by omega))
def noSplitAvg {α : Type} (q : α → Bool) (l : List α) := l.filter (fun x => !(q x))
def ordinaryAvg {α : Type} (N : α → Nat) (k : Nat) (l : List α) :=
  (l.filter (fun x => N x == k)).length
theorem complementAvg {α : Type} (q : α → Bool) (N : α → Nat) (l : List α) :
    (l.filter q).length + (noSplitAvg q l).length = l.length ∧
    sigma (l.filter q) N + sigma (noSplitAvg q l) N = sigma l N := by
  induction l with
  | nil => simp [sigma,noSplitAvg]
  | cons x l ih =>
    cases h : q x <;> simp [sigma,noSplitAvg,h] at * <;> omega
theorem weightAvg {α : Type} (q : α → Bool) (N : α → Nat) (l : List α) (k : Nat)
    (p : ∀ x ∈ l, q x = false → N x = k) :
    sigma (noSplitAvg q l) N = (l.length-(l.filter q).length)*k ∧
    l.length-(l.filter q).length ≤ ordinaryAvg N k l ∧ ordinaryAvg N k l ≤ l.length := by
  have e := (complementAvg q N l).1
  rw [show l.length-(l.filter q).length=(noSplitAvg q l).length by omega]
  clear e
  induction l with
  | nil => simp [sigma,noSplitAvg,ordinaryAvg]
  | cons x l ih =>
    have z := ih (fun y hy => p y (List.mem_cons_of_mem _ hy))
    cases h : q x with
    | false =>
      have a := p x List.mem_cons_self h
      simp [sigma,noSplitAvg,ordinaryAvg,h,a,Nat.succ_mul] at z ⊢
      omega
    | true =>
      by_cases a : N x = k <;> simp [sigma,noSplitAvg,ordinaryAvg,h,a] at z ⊢ <;> omega
def eventsAvg {α : Type} (bin : Nat → Nat → Nat) (r n s A : Nat)
    (q : α → Bool) (N : α → Nat) (l : List α) :=
  let k := typicalAvg bin r s
  let HC := densityAvg r*compositionAvg bin r s
  let R := rateAvg n s (constantAvg bin r)
  R (ordinaryAvg N k l) l.length 1 1 ∧
  R (sigma l N) (l.length*k) A HC ∧
  R (sigma (noSplitAvg q l) N) (sigma l N) HC A
theorem weighted_ratesAvg {α : Type} {bin : Nat → Nat → Nat} (h : binomialAvg bin)
    {r n s A : Nat} (hr : 3 ≤ r) (hs : s < n) (hn : 2*commonAvg bin r*(s+1) < n)
    (q : α → Bool) (N : α → Nat) (l : List α)
    (p : ∀ x ∈ l, q x = false → N x = typicalAvg bin r s)
    (f : finiteAvg bin r n s l.length (l.filter q).length A (sigma l N)) :
    eventsAvg bin r n s A q N l := by
  obtain ⟨a,b,c⟩ := finite_ratesAvg h hr hs f hn
  obtain ⟨w,v,u⟩ := weightAvg q N l _ p
  refine ⟨?_,b,?_⟩
  · obtain ⟨g,e,d,z⟩ := a
    refine ⟨g,e,d,?_⟩
    have i := Nat.mul_le_mul_left n v
    have j := Nat.mul_le_mul_left n u
    simp only [closeAvg,Nat.mul_one] at z ⊢
    omega
  · rw [w]
    exact c
theorem random_lengthsAvg {α : Type} {bin : Nat → Nat → Nat} (h : binomialAvg bin)
    {r : Nat} (hr : 3 ≤ r) (s A : Nat → Nat) (sm : smallAvg s)
    (q : Nat → α → Bool) (N : Nat → α → Nat) (l : Nat → List α)
    (data : eventuallyAvg fun n =>
      (∀ x ∈ l n, q n x = false → N n x = typicalAvg bin r (s n)) ∧
      finiteAvg bin r n (s n) (l n).length ((l n).filter (q n)).length (A n) (sigma (l n) (N n))) :
    eventuallyAvg (fun n => eventsAvg bin r n (s n) (A n) (q n) (N n) (l n)) := by
  obtain ⟨i,hi⟩ := data
  obtain ⟨j,hj⟩ := thresholdAvg sm (2*commonAvg bin r)
  obtain ⟨k,hk⟩ := sm 1
  refine ⟨i+j+k,?_⟩
  intro n hn
  have u : 1*s n < n := hk n (by omega)
  rw [Nat.one_mul] at u
  obtain ⟨p,f⟩ := hi n (by omega)
  exact weighted_ratesAvg h hr u (hj n (by omega)) (q n) (N n) (l n) p f
theorem split_fourAvg {α : Type} {bin : Nat → Nat → Nat} (h : binomialAvg bin)
    (q : Nat → α → Bool) (N : Nat → α → Nat) (l : Nat → List α)
    (data : eventuallyAvg fun n =>
      (∀ x ∈ l n, q n x = false → N n x = typicalAvg bin 4 1) ∧
      finiteAvg bin 4 n 1 (l n).length ((l n).filter (q n)).length 32 (sigma (l n) (N n))) :
    tendsAvg (fun n => sigma ((l n).filter (q n)) (N n))
      (fun n => sigma (l n) (N n)) (fun _ => 1) (fun _ => 2) := by
  obtain ⟨i,hi⟩ := data
  have eq (n) (hn : i ≤ n) : sigma ((l n).filter (q n)) (N n) +
      ((l n).length-((l n).filter (q n)).length)*typicalAvg bin 4 1 = sigma (l n) (N n) := by
    rw [← (weightAvg (q n) (N n) (l n) _ (hi n hn).1).1]
    exact (complementAvg (q n) (N n) (l n)).2
  have z := half_fourAvg h (fun n => (l n).length) (fun n => ((l n).filter (q n)).length)
    (fun n => sigma (l n) (N n)) ⟨i,fun n hn => (hi n hn).2⟩
    ⟨i,fun n hn => by have := eq n hn; omega⟩
  intro M
  obtain ⟨j,hj⟩ := z M
  refine ⟨i+j,?_⟩
  intro n hn
  have a := hj n (by omega)
  have b := eq n (by omega)
  dsimp only at a ⊢
  rw [show sigma (l n) (N n)-((l n).length-((l n).filter (q n)).length)*typicalAvg bin 4 1 =
    sigma ((l n).filter (q n)) (N n) by omega] at a
  exact a
theorem chooseAvg : binomialAvg chooseSpc := chooseSpc_fall
theorem site_listAvg (n : Nat) [NeZero n] :
    (List.range n).map (Fin.ofNat n) = List.finRange n := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  have k : i < n := by simpa using hj
  apply Fin.ext
  simp [List.getElem_finRange,Fin.val_ofNat,Nat.mod_eq_of_lt k]
theorem sum_sitesAvg {n : Nat} [NeZero n] (f : Nat → Nat) (g : Fin n → Int)
    (e : ∀ i, g (Fin.ofNat n i) = f i) : S g = sigma (List.range n) f := by
  rw [S,tot,← site_listAvg,List.map_map]
  simp only [Function.comp_def,e]
  induction List.range n with
  | nil => simp [sigma]
  | cons a t ih => simp only [sigma,List.map_cons,List.sum_cons,Int.natCast_add] at *; rw [ih]
theorem sum_flatAvg {α β : Type} (l : List α) (f : α → List β) (g : β → Nat) :
    sigma (l.flatMap f) g = sigma l (fun x => sigma (f x) g) := by
  induction l <;> simp_all [sigma,List.sum_append]
def zipsAvg (n : Nat) [NeZero n] : Block → Block → Walks n
  | x::xs, a::as => (Fin.ofNat n x,a)::zipsAvg n xs as
  | _,_ => []
def indicatorAvg {n : Nat} [NeZero n] (f : Profile n) (a x : Block) :=
  (covered (fun v => f v + visits (zipsAvg n x a) v)).toNat
theorem enumeratedAvg {n : Nat} [NeZero n] (f : Profile n) (a : Block) :
    placements a f = (sigma (wordsSpc n a.length) (indicatorAvg f a) : Int) := by
  induction a generalizing f with
  | nil =>
    simp only [placements,wordsSpc,List.length_nil,sigma,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Nat.add_zero,indicatorAvg,zipsAvg,visits,Int.add_zero]
    unfold covered
    split <;> rfl
  | cons a as ih =>
    rw [placements,List.length_cons,wordsSpc,sum_flatAvg]
    apply sum_sitesAvg
    intro i
    rw [ih]
    unfold indicatorAvg
    simp only [sigma,List.map_map,Function.comp_def,zipsAvg,visits,Int.add_assoc]
def placementsAvg (n : Nat) [NeZero n] : Block → Int
  | [] => 0
  | a::as => placements as (arc 0 a : Profile n)
def actualAvg : Nat → Block → Nat
  | 0, _ => 0
  | n+1, a => (placementsAvg (n+1) a).toNat
theorem anchored_sumAvg (n : Nat) [NeZero n] (a : Block) (ha : 0 < a.length) :
    placementsAvg n a =
      (sigma (anchorSpc n a.length) (indicatorAvg (fun _ : Fin n => 0) a) : Int) := by
  cases a with
  | nil => contradiction
  | cons a as =>
    rw [placementsAvg,enumeratedAvg]
    unfold indicatorAvg
    simp only [anchorSpc,List.length_cons,Nat.add_sub_cancel,sigma,List.map_map,
      Function.comp_def,zipsAvg,visits,Int.zero_add,Fin.ofNat_zero]
theorem actual_eqAvg (n : Nat) [NeZero n] (a : Block) (ha : 0 < a.length) :
    (actualAvg n a : Int) = placementsAvg n a := by
  cases n with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ n =>
    rw [actualAvg,anchored_sumAvg _ _ ha,Int.toNat_natCast]
theorem zip_walksAvg (n : Nat) [NeZero n] (x a : Block) (e : x.length=a.length) :
    zipsAvg n x a = walksSep a.length (startsSep n x) (readSep a) := by
  induction a generalizing x with
  | nil => cases x <;> simp_all [zipsAvg,walksSep]
  | cons b a ih =>
    cases x with
    | nil => contradiction
    | cons y x =>
      simp only [List.length_cons,Nat.succ.injEq] at e
      rw [zipsAvg,ih x e]
      simp only [walksSep,List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,
        Function.comp_def,startsSep,readSep,List.getElem?_cons_zero,
        List.getElem?_cons_succ,Option.getD_some]
def successfulAvg (n : Nat) [NeZero n] (x a : Block) :=
  (List.finRange n).all fun v => decide (2 ≤ visits (zipsAvg n x a) v)
theorem filter_winAvg (n : Nat) [NeZero n] (r s : Nat) (x a : Block) (e : x.length=r) :
    a ∈ (admSpc n r s).filter (successfulAvg n x) ↔ a ∈ winsSep r s (startsSep n x) := by
  simp only [List.mem_filter,admSpc_iff,successfulAvg,List.all_eq_true,List.mem_finRange,
    decide_eq_true_eq,true_implies,win_iffSep]
  by_cases ha : a.length = r
  · have q := zip_walksAvg n x a (e.trans ha.symm)
    rw [ha] at q
    rw [q]
    have z : (∀ t ∈ a, 0<t ∧ t<n) ↔
        ∀ i, i<r → 0<readSep a i ∧ readSep a i<n := by
      constructor
      · intro u i hi
        apply u
        exact List.mem_of_getElem? (i:=i) (by simp [readSep,List.getElem?_eq_getElem
          (show i<a.length by omega)])
      · intro u t ht
        rw [← rebuildSep ha] at ht
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
        exact u i (List.mem_range.mp hi)
    rw [z]
    simp only [and_assoc]
  · simp [ha]
theorem filter_countAvg (n : Nat) [NeZero n] (r s : Nat) (x : Block) (e : x.length=r) :
    ((admSpc n r s).filter (successfulAvg n x)).length =
      (winsSep r s (startsSep n x)).length := by
  exact Nat.le_antisymm
    (subsetSpc ((boundedSpc_nodup _ _ _ _).filter _) (fun a => (filter_winAvg n r s x a e).mp))
    (subsetSpc (win_ndSep _ _ _) (fun a => (filter_winAvg n r s x a e).mpr))
theorem indicator_countAvg (n : Nat) [NeZero n] (l : List Block) (x : Block) :
    sigma l (fun a => indicatorAvg (fun _ : Fin n => 0) a x) =
      (l.filter (successfulAvg n x)).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change indicatorAvg (fun _ : Fin n => 0) a x + sigma l _ = _
    rw [ih]
    have e : indicatorAvg (fun _ : Fin n => 0) a x =
        (if successfulAvg n x a then 1 else 0) := by
      simp only [indicatorAvg,covered,Int.zero_add,successfulAvg]
      split <;> simp_all
    rw [e]
    cases h : successfulAvg n x a <;> simp [h,Nat.add_comm]
theorem words_sizeAvg (n r : Nat) (hr : 0 < r) (x : Block) (hx : x ∈ anchorSpc n r) :
    x.length = r := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  rw [List.length_cons,((words_memSpc n _ a).mp ha).1]
  omega
def startsCountAvg (n : Nat) [NeZero n] (r s : Nat) (x : Block) :=
  (winsSep r s (startsSep n x)).length
theorem starts_firstAvg (n : Nat) [NeZero n] (r s : Nat) (hr : 0 < r) :
    sigma (admSpc n r s) (actualAvg n) =
      sigma (anchorSpc n r) (startsCountAvg n r s) := by
  let F := fun a => indicatorAvg (fun _ : Fin n => 0) a
  have q : sigma (admSpc n r s) (actualAvg n) =
      sigma (admSpc n r s) (fun a => sigma (anchorSpc n r) (F a)) := by
    apply congDrp
    intro a ha
    have u := ((admSpc_iff _ _ _ _).mp ha).1
    have e := actual_eqAvg n a (by omega)
    rw [anchored_sumAvg n a (by omega),u] at e
    exact Int.ofNat_inj.mp e
  rw [q,commuteDrp]
  apply congDrp
  intro x hx
  rw [startsCountAvg,← filter_countAvg n r s x (words_sizeAvg n r hr x hx)]
  exact indicator_countAvg n _ x
theorem aggregateAvg (l k : List Block) (w : Block → Nat) (A U : Nat)
    (dl : l.Nodup) (dk : k.Nodup) (sub : k ⊆ l)
    (ex : ∀ a ∈ k, w a = A) (ub : ∀ a ∈ l, w a ≤ U) :
    k.length*A ≤ sigma l w ∧ sigma l w ≤ k.length*A+(l.length-k.length)*U := by
  let p := fun a => decide (a ∈ k)
  have le : (l.filter p).length = k.length := by
    apply Nat.le_antisymm
    · apply subsetSpc (dl.filter _)
      intro a ha
      exact of_decide_eq_true (List.mem_filter.mp ha).2
    · apply subsetSpc dk
      intro a ha
      exact List.mem_filter.mpr ⟨sub ha,decide_eq_true ha⟩
  have a : sigma (l.filter p) w = k.length*A := by
    rw [congDrp _ w (fun _ => A) (fun x hx => ex _ (of_decide_eq_true (List.mem_filter.mp hx).2)),
      constDrp,le,Nat.mul_comm]
  have b := monotoneDrp (noSplitAvg p l) w (fun _ => U)
    (fun x hx => ub _ (List.mem_filter.mp hx).1)
  obtain ⟨d,e⟩ := complementAvg p w l
  rw [le] at d
  rw [constDrp,show (noSplitAvg p l).length=l.length-k.length by omega,Nat.mul_comm] at b
  omega
theorem all_finiteAvg (n r s : Nat) (hr : 3 ≤ r) (hs : s<n) :
    finiteAvg chooseSpc r n s (admSpc n r s).length
      ((admSpc n r s).filter (splitSpc n s)).length (sumDrp chooseSpc r s)
      (sigma (admSpc n r s) (actualAvg n)) := by
  have hn : 0 < n := by omega
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨u,v⟩ := sum_boundsDrp r s hr
  refine ⟨count_admSpc n r s hr hs,List.length_filter_le _ _,split_boundSpc n r s hs,u,v,?_⟩
  rw [starts_firstAvg n r s (by omega)]
  have z := aggregateAvg (anchorSpc n r) (startsSpc n r s) (startsCountAvg n r s)
    (sumDrp chooseSpc r s) (factorial r*compositionAvg chooseSpc r s)
    (nodup_anchorSpc _ _) (nodup_startsSpc _ _ _ (by omega)) (subset_startsSpc _ _ _ (by omega))
    (fun a ha => exact_countSep a (by omega) hs ha)
    (fun a _ => general_upperSep (startsSep n a) (by omega) hs)
  rw [count_anchorSpc,count_startsSpc _ _ _ (by omega)] at z
  unfold spacedAvg
  rw [Nat.mul_assoc (n^(r-1)-_)]
  exact z
theorem expansionsAvg (n r s : Nat) (hr : 3 ≤ r) (hs : s<n) :
    closeAvg (factorial (r-1)*(admSpc n r s).length) (densityAvg r*n^(r-1))
      (listsCoeffAvg chooseSpc r*(s+1)*n^(r-2)) ∧
    closeAvg (startsSpc n r s).length (n^(r-1)) (coeffAvg r*(s+1)*n^(r-2)) := by
  constructor
  · exact clearAvg (by omega) (by omega)
      (list_estimateAvg chooseAvg r n s _ hr hs (count_admSpc n r s hr hs))
  · rw [count_startsSpc _ _ _ (by omega)]
    exact clearAvg (by omega) (show 0<n by omega)
      (spaced_estimateAvg chooseAvg r n s hr).2
def totalAvg (n r s : Nat) := sigma (admSpc n r s) (actualAvg n)
def scaleTotalAvg (n r s : Nat) := (admSpc n r s).length * typicalAvg chooseSpc r s
theorem valid_rangeAvg {s : Nat → Nat} (sm : smallAvg s) :
    eventuallyAvg (fun n => s n < n) := by
  simpa only [Nat.one_mul] using sm 1
theorem first_formulaAvg (r : Nat) (hr : 3 ≤ r) (s : Nat → Nat) (sm : smallAvg s) :
    eventuallyAvg fun n => rateAvg n (s n) (constantAvg chooseSpc r)
      (totalAvg n r (s n)) (scaleTotalAvg n r (s n)) (sumDrp chooseSpc r (s n))
      (densityAvg r*compositionAvg chooseSpc r (s n)) := by
  obtain ⟨i,hi⟩ := valid_rangeAvg sm
  obtain ⟨j,hj⟩ := thresholdAvg sm (2*commonAvg chooseSpc r)
  exact ⟨i+j,fun n hn => (finite_ratesAvg chooseAvg hr (hi n (by omega))
    (all_finiteAvg n r (s n) hr (hi n (by omega))) (hj n (by omega))).2.1⟩
theorem first_limitAvg (r : Nat) (hr : 4 ≤ r) :
    0 < densityAvg r ∧ (3*densityAvg r-r)+r=3*densityAvg r ∧
    tendsAvg (fun n => totalAvg n r 1) (fun n => scaleTotalAvg n r 1)
      (fun _ => 3*densityAvg r-r) (fun _ => densityAvg r) := by
  have id := sum_ratioDrp r hr
  rw [(sum_oneDrp r hr).2,bin_oneAvg chooseAvg r (by omega),
    Nat.mul_comm (3*HDrp r),← Nat.mul_add] at id
  refine ⟨density_posAvg r (by omega),Nat.eq_of_mul_eq_mul_left (by omega) id,?_⟩
  apply mean_oneAvg chooseAvg hr (fun n => (admSpc n r 1).length)
    (fun n => ((admSpc n r 1).filter (splitSpc n 1)).length) (fun n => totalAvg n r 1)
  refine ⟨2,?_⟩
  intro n hn
  have a := all_finiteAvg n r 1 (by omega) (by omega)
  rw [(sum_oneDrp r hr).2] at a
  exact a
def baselineAvg (r : Nat) :=
  ∀ (n s : Nat) [NeZero n], s<n → ∀ (a : Nat) (as : Block), a::as ∈ admSpc n r s →
    splitSpc n s (a::as) = false →
    placements as (arc (0 : Fin n) a) = (↑(factorial (r-1)*chooseSpc (s+r-1) (r-1)) : Int)
theorem no_splitAvg {r : Nat} (base : baselineAvg r) (n s : Nat) (hr : 3 ≤ r) (hs : s<n)
    (a : Block) (mem : a ∈ admSpc n r s) (no : splitSpc n s a = false) :
    actualAvg n a = typicalAvg chooseSpc r s := by
  letI : NeZero n := ⟨by omega⟩
  have z := ((admSpc_iff _ _ _ _).mp mem).1
  apply Int.ofNat_inj.mp
  rw [actual_eqAvg n a (by omega)]
  cases a with
  | nil => simp at z; omega
  | cons b bs => exact base n s hs b bs mem no
theorem theorem_threeAvg (r : Nat) (hr : 3 ≤ r) (base : baselineAvg r)
    (s : Nat → Nat) (sm : smallAvg s) :
    eventuallyAvg fun n => eventsAvg chooseSpc r n (s n) (sumDrp chooseSpc r (s n))
      (splitSpc n (s n)) (actualAvg n) (admSpc n r (s n)) := by
  apply random_lengthsAvg chooseAvg hr s (fun n => sumDrp chooseSpc r (s n)) sm
    (fun n => splitSpc n (s n)) actualAvg (fun n => admSpc n r (s n))
  obtain ⟨i,hi⟩ := valid_rangeAvg sm
  exact ⟨i,fun n hn => ⟨no_splitAvg base n _ hr (hi n hn),all_finiteAvg n r _ hr (hi n hn)⟩⟩
theorem joint_countAvg (n : Nat) [NeZero n] (l : List Block) (ne : ∀ a ∈ l, 0 < a.length) :
    tot l (fun a => placements a (fun _ : Fin n => 0)) =
      (↑(n*sigma l (actualAvg n)) : Int) := by
  induction l with
  | nil => simp [sigma]
  | cons a l ih =>
    have pos := ne a List.mem_cons_self
    have k := ih (fun b hb => ne b (List.mem_cons_of_mem _ hb))
    rw [tc,k]
    change _ = (↑(n*(actualAvg n a + sigma l (actualAvg n))) : Int)
    rw [Nat.mul_add,Int.natCast_add,Int.natCast_mul n (actualAvg n a),actual_eqAvg n a pos]
    cases a with
    | nil => contradiction
    | cons x xs => rw [any_total,placementsAvg]
def turnsAvg (n : Nat) (a : Block) :=
  (cuts a).any fun p =>
    !p.1.isEmpty && !p.2.isEmpty && decide (p.1.sum=n ∨ p.1.sum=2*n)
theorem turns_iffAvg (n : Nat) (a : Block) :
    turnsAvg n a ↔ ∃ x y, (x,y) ∈ cuts a ∧ x ≠ [] ∧ y ≠ [] ∧ (x.sum=n ∨ x.sum=2*n) := by
  simp only [turnsAvg,List.any_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    List.isEmpty_eq_false_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨u,v⟩,h,⟨i,j⟩,p⟩; exact ⟨u,v,h,i,j,p⟩
  · rintro ⟨u,v,h,i,j,p⟩; exact ⟨(u,v),h,⟨i,j⟩,p⟩
theorem turns_splitAvg (n r : Nat) (a : Block) (hn : 1<n) (m : a ∈ admSpc n r 1) :
    turnsAvg n a = splitSpc n 1 a := by
  apply Bool.eq_iff_iff.mpr
  rw [turns_iffAvg,split_iffSpc]
  constructor
  · rintro ⟨x,y,h,i,j,e⟩
    refine ⟨x,y,h,i,j,?_⟩
    rcases e with u|u
    · rw [u,Nat.mod_self]; decide
    · rw [u,Nat.mul_mod_left]; decide
  · rintro ⟨x,y,h,i,j,e⟩
    obtain ⟨_,mass,b⟩ := (admSpc_iff _ _ _ _).mp m
    have positive (u v : Block) (uv : (u,v) ∈ cuts a) (ne : u ≠ []) : 0<u.sum := by
      cases u with
      | nil => contradiction
      | cons z l =>
        have u := (b z (cuts_memSpc a _ _ uv z (Or.inl List.mem_cons_self))).1
        rw [List.sum_cons]
        omega
    have flip := flip_cutSpc _ _ _ h
    have px := positive x y h i
    have py := positive y x flip j
    have q := (split_data _ _ h).1
    change x.sum+y.sum=a.sum at q
    have p := sums_coverSpc n 1 x.sum hn (by omega) e
    obtain ⟨k,hk,mem⟩ := List.mem_flatMap.mp p
    obtain ⟨d,hd,g⟩ := List.mem_map.mp mem
    have z : x.sum=n ∨ x.sum=2*n ∨ y.sum=n ∨ y.sum=2*n := by
      have h1 := List.mem_range.mp hk
      have h2 := List.mem_range.mp hd
      have k0 : k=0 ∨ k=1 ∨ k=2 := by omega
      rcases k0 with rfl|rfl|rfl <;> omega
    rcases z with u|u|u
    · exact ⟨x,y,h,i,j,Or.inl u⟩
    · exact ⟨x,y,h,i,j,Or.inr u⟩
    · exact ⟨y,x,flip,j,i,u⟩
theorem no_split_fourAvg (n : Nat) (hn : 1<n) (xs : Block) (m : xs ∈ admSpc n 4 1)
    (no : splitSpc n 1 xs = false) : actualAvg n xs = typicalAvg chooseSpc 4 1 := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨len,mass,bounds⟩ := (admSpc_iff _ _ _ _).mp m
  cases xs with
  | nil => simp at len
  | cons a xs =>
    cases xs with
    | nil => simp at len
    | cons b xs =>
      cases xs with
      | nil => simp at len
      | cons c xs =>
        cases xs with
        | nil => simp at len
        | cons d xs =>
          have empty : xs=[] := by simpa using len
          subst xs
          have cut (u v : Block) (h : (u,v) ∈ cuts [a,b,c,d]) (i : u≠[]) (j : v≠[]) :
              ¬ u.sum%n≤1 := by
            intro e
            have z := (split_iffSpc _ _ _).mpr ⟨u,v,h,i,j,e⟩
            simp [no] at z
          have one (x : Nat) (u : Block) (h : ([x],u) ∈ cuts [a,b,c,d]) (ne : u≠[]) :
              x ≠ 1 := by
            intro he
            apply cut _ _ h (by simp) ne
            simp [he,Nat.mod_eq_of_lt hn]
          have two (x y : Nat) (u : Block) (h : ([x,y],u) ∈ cuts [a,b,c,d]) (ne : u≠[]) :
              x+y ≠ n := by
            intro he
            apply cut _ _ h (by simp) ne
            simp [he]
          have p : pairs n a b c d = 0 := by
            simp only [pairs,ite_eq_right (one a [b,c,d] (by simp [cuts]) (by simp)),
              ite_eq_right (one b [a,c,d] (by simp [cuts]) (by simp)),
              ite_eq_right (one c [a,b,d] (by simp [cuts]) (by simp)),
              ite_eq_right (one d [a,b,c] (by simp [cuts]) (by simp)),
              ite_eq_right (two a b [c,d] (by simp [cuts]) (by simp)),
              ite_eq_right (two a c [b,d] (by simp [cuts]) (by simp)),
              ite_eq_right (two a d [b,c] (by simp [cuts]) (by simp)),
              ite_eq_right (two b c [a,d] (by simp [cuts]) (by simp)),
              ite_eq_right (two b d [a,c] (by simp [cuts]) (by simp)),
              ite_eq_right (two c d [a,b] (by simp [cuts]) (by simp))]
          simp only [List.sum_cons,List.sum_nil] at mass
          apply Int.ofNat_inj.mp
          rw [actual_eqAvg n _ (by simp),placementsAvg,
            four_count n a b c d (bounds a (by simp)) (bounds b (by simp))
              (bounds c (by simp)) (bounds d (by simp)) (by omega),p]
          rw [show typicalAvg chooseSpc 4 1 = 24 by rfl]
          simp [score]
theorem second_limitAvg :
    tendsAvg (fun n => sigma ((admSpc n 4 1).filter (splitSpc n 1)) (actualAvg n))
      (fun n => totalAvg n 4 1) (fun _ => 1) (fun _ => 2) := by
  apply split_fourAvg chooseAvg (fun n => splitSpc n 1) actualAvg (fun n => admSpc n 4 1)
  refine ⟨2,?_⟩
  intro n hn
  have u := all_finiteAvg n 4 1 (by omega) (by omega)
  rw [(sum_oneDrp 4 (by omega)).2] at u
  exact ⟨no_split_fourAvg n (by omega),u⟩
theorem abstractAvg :
    tendsAvg (fun n => ((admSpc n 4 1).filter (turnsAvg n)).length)
      (fun n => (admSpc n 4 1).length) (fun _ => 0) (fun _ => 1) ∧
    tendsAvg (fun n => sigma ((admSpc n 4 1).filter (turnsAvg n)) (actualAvg n))
      (fun n => totalAvg n 4 1) (fun _ => 1) (fun _ => 2) := by
  have e (n : Nat) (hn : 1<n) :
      (admSpc n 4 1).filter (turnsAvg n) = (admSpc n 4 1).filter (splitSpc n 1) :=
    List.filter_congr fun a m => turns_splitAvg n 4 a hn m
  constructor
  · apply tends_rateAvg (K:=constantAvg chooseSpc 4) (constant_smallAvg 1)
    refine ⟨2*commonAvg chooseSpc 4*(1+1)+2,?_⟩
    intro n hn
    have u := (finite_ratesAvg chooseAvg (by decide) (show 1<n by omega)
      (all_finiteAvg n 4 1 (by decide) (by omega)) (by omega)).1
    obtain ⟨p,q,b,h⟩ := u
    rw [e n (by omega)]
    refine ⟨p,q,b,?_⟩
    have z := List.length_filter_le (splitSpc n 1) (admSpc n 4 1)
    have w := congrArg (fun x => n*x) (Nat.sub_add_cancel z)
    simp only [closeAvg,Nat.mul_one,Nat.mul_zero,Nat.mul_add] at h w ⊢
    omega
  · intro M
    obtain ⟨i,hi⟩ := second_limitAvg M
    refine ⟨i+2,?_⟩
    intro n hn
    dsimp only
    rw [e n (by omega)]
    exact hi n (by omega)
end Circle
