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
variable {n : Nat}
def bumpD (x : Fin n) (y : Profile n) : Profile n := fun v => y v + hit x v
def dropD (x : Fin n) (y : Profile n) : Profile n := fun v => y v - hit x v
def labels : Nat → (Profile n → Int) → Int
  | 0, H => H (fun _ => 0)
  | m+1, H => S fun x => labels m (fun y => H (bumpD x y))
def testHist (u v : Profile n) : Int :=
  if (List.finRange n).all (fun i => u i == v i) then 1 else 0
theorem test_iff (u v : Profile n) :
    testHist u v = (if (∀ i, u i=v i) then 1 else 0) := by
  simp [testHist,List.all_eq_true,List.mem_finRange]
def allocations (m : Nat) (u : Profile n) := labels m (testHist u)
def doubles (u : Profile n) := S (fun x => if u x=2 then 1 else 0)
theorem hit_sum (x : Fin n) : S (hit x) = 1 := by
  have e : hit x = fun y => hit y x * 1 := by
    funext y
    simp only [hit,Int.mul_one,eq_comm (a:=x) (b:=y)]
  rw [e]
  exact pick x (fun _ => 1)
theorem labels_congr (m : Nat) (F G : Profile n → Int)
    (eq : ∀ y, (∀ x, 0 ≤ y x) → S y = m → F y = G y) :
    labels m F = labels m G := by
  induction m generalizing F G with
  | zero =>
    rw [labels,labels]
    apply eq _ (fun _ => Int.le_refl _)
    simp [scon]
  | succ m ih =>
    rw [labels,labels]
    congr 1
    funext x
    apply ih
    intro y hy h
    apply eq
    · intro v
      have := hy v
      unfold bumpD hit
      split <;> omega
    · unfold bumpD
      rw [sadd,hit_sum,h]
      omega
theorem S_swap_any {k : Nat} (f : Fin n → Fin k → Int) :
    S (fun x => S (f x)) = S (fun y => S (fun x => f x y)) := by
  suffices ∀ (l : List (Fin n)),
      tot l (fun x => S (f x)) = S (fun y => tot l (fun x => f x y)) from this _
  intro l
  induction l with
  | nil => simp [scon]
  | cons x xs ih => simp only [tc,sadd,ih]
theorem labels_swap (m k : Nat) (F : Profile n → Fin k → Int) :
    labels m (fun y => S (F y)) = S (fun x => labels m (fun y => F y x)) := by
  induction m generalizing F with
  | zero => rfl
  | succ m ih =>
    simp only [labels,ih (fun y => F (bumpD _ y))]
    exact S_swap_any (fun x z => labels m fun y => F (bumpD x y) z)
theorem alloc_next (m : Nat) (u : Profile n) :
    allocations (m+1) u = S (fun x => allocations m (dropD x u)) := by
  rw [allocations,labels]
  congr 1
  funext x
  apply labels_congr
  intro y _ _
  simp only [test_iff]
  have eq : (∀ i, u i=bumpD x y i) ↔ (∀ i, dropD x u i=y i) := by
    unfold bumpD dropD
    constructor <;> intro h i <;> have := h i <;> omega
  by_cases h : ∀ i, u i=bumpD x y i
  · rw [ite_eq_left h,ite_eq_left (eq.mp h)]
  · rw [ite_eq_right h,ite_eq_right (mt eq.mpr h)]
theorem alloc_neg (m : Nat) (u : Profile n) (x : Fin n) (h : u x < 0) :
    allocations m u = 0 := by
  have z (k : Nat) : labels (n:=n) k (fun _ => 0) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [labels,ih,scon,Int.mul_zero]
  rw [← z m]
  apply labels_congr
  intro y hy _
  rw [test_iff,ite_eq_right]
  intro e
  have := hy x
  rw [e] at h
  omega
theorem double_change (u : Profile n) (x : Fin n) :
    doubles (dropD x u) = doubles u + (if u x=3 then 1 else 0) - (if u x=2 then 1 else 0) := by
  have eq : (fun v => if dropD x u v=2 then (1:Int) else 0) = fun v =>
      (if u v=2 then 1 else 0) + (if u x=3 then 1 else 0)*hit x v -
      (if u x=2 then 1 else 0)*hit x v := by
    funext v
    by_cases h : x=v
    · subst v
      simp [dropD,hit]
      grind
    · simp [dropD,hit,h]
  unfold doubles
  rw [eq,ssub,sadd,smul,smul,hit_sum,Int.mul_one,Int.mul_one]
theorem double_nonneg (u : Profile n) : 0 ≤ doubles u := by
  unfold doubles S
  induction List.finRange n with
  | nil => simp
  | cons x xs ih => rw [tc]; split <;> omega
theorem allocations_scaled (m : Nat) (u : Profile n) (hu : ∀ v, 0 ≤ u v ∧ u v ≤ 2)
    (mass_eq : S u = m) :
    (2:Int)^(doubles u).toNat * allocations m u = factorial m := by
  induction m generalizing u with
  | zero =>
    have h (x) := vanishes u (fun y => (hu y).1) mass_eq x
    simp [allocations,labels,test_iff,h,doubles,scon,factorial]
  | succ m ih =>
    have e (x : Fin n) : (2:Int)^(doubles u).toNat * allocations m (dropD x u)
        = (factorial m:Int) * u x := by
      have b := hu x
      by_cases q : u x=0
      · rw [alloc_neg _ _ x (by simp [dropD,hit,q]),q,Int.mul_zero,Int.mul_zero]
      have p : ∀ v, 0 ≤ dropD x u v ∧ dropD x u v ≤ 2 := by
        intro v
        have := hu v
        unfold dropD hit
        split <;> grind
      have s : S (dropD x u) = m := by
        unfold dropD
        rw [ssub,hit_sum,mass_eq]
        omega
      have a := ih _ p s
      have d := double_change u x
      have l := double_nonneg (dropD x u)
      rcases (show u x=1 ∨ u x=2 by omega) with h|h
      · simp [h] at d
        rw [h,Int.mul_one,← d,a]
      · simp [h] at d
        have r : (doubles u).toNat = (doubles (dropD x u)).toNat+1 := by omega
        rw [h,r,Int.pow_succ,Int.mul_right_comm,a]
    rw [alloc_next,← smul]
    simp only [e,smul,mass_eq,factorial,Int.natCast_mul]
    rw [Int.mul_comm]
def sig (k : Nat) (f : Nat → Int) := tot (List.range k) f
theorem sig_zero (f : Nat → Int) : sig 0 f = 0 := rfl
theorem sig_succ (k : Nat) (f : Nat → Int) :
    sig (k+1) f = sig k f + f k := by
  simp [sig,tot,List.range_succ]
theorem sig_congr (k : Nat) (f g : Nat → Int) (h : ∀ i, i<k → f i=g i) : sig k f = sig k g := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sig_succ,sig_succ,h k (by omega),ih (fun i hi => h i (by omega))]
theorem sig_const (k : Nat) (a : Int) : sig k (fun _ => a) = k*a := by
  induction k with
  | zero => simp [sig_zero]
  | succ k ih => rw [sig_succ,ih]; simp [Int.add_mul]
theorem sig_plus (k : Nat) (f g : Nat → Int) :
    sig k (fun i => f i+g i) = sig k f + sig k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sig_succ,ih]; omega
theorem sig_times (k : Nat) (a : Int) (f : Nat → Int) :
    sig k (fun i => a*f i) = a * sig k f := by
  induction k with
  | zero => simp [sig_zero]
  | succ k ih => rw [sig_succ,ih,sig_succ,Int.mul_add]
theorem sig_fin (f : Profile n) (g : Nat → Int) (h : ∀ i, f i = g i.val) :
    S f = sig n g := by
  have e : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem <;> simp
  unfold S sig tot
  rw [← e,List.map_map]
  have r : f = g ∘ Fin.val := funext h
  rw [r]
theorem sig_pick (k u : Nat) (hu : u < k) (f : Nat → Int) :
    sig k (fun v => (if v=u then 1 else 0)*f v) = f u := by
  let x : Fin k := ⟨u,hu⟩
  have p := pick x (fun i => f i.val)
  refine Eq.trans ?_ p
  symm
  apply sig_fin
  intro i
  simp only [hit,Fin.ext_iff,x]
theorem sig_unit (k u : Nat) (hu : u < k) :
    sig k (fun v => if v=u then 1 else 0) = 1 := by
  simpa only [Int.mul_one] using sig_pick k u hu (fun _ => 1)
theorem sig_rect (k d : Nat) (f : Nat → Int) :
    sig (k*d) f = sig k (fun j => sig d (fun u => f (j*d+u))) := by
  induction k with
  | zero => simp [sig_zero]
  | succ k ih =>
    rw [sig_succ,← ih,Nat.succ_mul]
    simp [sig,tot,List.range_add,Function.comp_def]
theorem labels_sig (m k : Nat) (F : Profile n → Nat → Int) :
    labels m (fun y => sig k (F y)) = sig k (fun x => labels m (fun y => F y x)) := by
  have e (f : Nat → Int) : sig k f = S (n:=k) (fun i => f i.val) :=
    (sig_fin _ _ (fun _ => rfl)).symm
  simp only [e]
  exact labels_swap m k (fun y i => F y i.val)
variable [NeZero n]
def drift (b : Fin n) (y : Profile n) : Profile n :=
  fun i => y i-y (i+inv b)
def needD (b v : Fin n) : Profile n :=
  fun i => hit v i - hit (v+1) i - hit 0 i + hit (b+1) i
abbrev validD (b v : Fin n) (y : Profile n) := ∀ i, drift b y i = needD b v i
theorem short_hist (m : Nat) (b : Fin n) (f : Profile n) (as : List (Fin n)) :
    Bal (List.replicate m b ++ as) f =
      labels m (fun y => Bal as (fun v => f v + drift b y v)) := by
  induction m generalizing f with
  | zero => simp [labels,drift]
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append,Bal,labels]
    congr 1
    funext x
    rw [ih]
    congr 1
    funext y
    congr 1
    funext v
    have e : hit (x+b) v = hit x (v+inv b) := by simp only [hit,move x b v]
    simp only [stepD,drift,bumpD,e]
    omega
theorem regular_bal (d m : Nat) (s : d+1+m*d=2*n+1) :
    placements (List.replicate m d) (arc (0:Fin n) (d+1)) =
      S (fun v => labels m (fun y => if validD (Fin.ofNat n d) v y then 1 else 0)) := by
  have a : S (arc (0 : Fin n) (d+1)) + ((List.replicate m d).sum:Int) = 2*(n:Int)+1 := by
    have r (l : Nat) : (List.replicate l d).sum = l*d := by
      induction l with
      | zero => simp
      | succ k ih => rw [List.replicate_succ,List.sum_cons,ih,Nat.succ_mul,Nat.add_comm]
    rw [mass,r]
    omega
  let b := Fin.ofNat n d
  have e : D (arc (0 : Fin n) (d+1)) = dif 0 (b+1) := by
    funext x
    rw [darc,plus_one,dif,Fin.zero_add]
  rw [cover_balance _ _ a,e,List.map_replicate,short_hist,← labels_swap]
  congr 1
  funext y
  let f := fun v => dif 0 (b+1) v + drift b y v
  rw [Bal,← shift 1 (fun v => Bal [] (stepD f (Fin.ofNat n (n-1)) v))]
  congr 1
  funext v
  have z : v+1+Fin.ofNat n (n-1) = v := by
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have eq : 1+Fin.ofNat n (n-1) = (0:Fin n) := by
      change Fin.ofNat n 1 + _ = _
      rw [mod_addD,show 1+(n-1)=n by omega]
      exact Fin.ext (Nat.mod_self _)
    rw [assoc,eq,Fin.add_zero]
  have q : (∀ i, stepD f (Fin.ofNat n (n-1)) (v+1) i = 0) ↔ validD b v y := by
    unfold validD stepD f dif needD
    rw [z]
    constructor <;> intro h i <;> have := h i <;> omega
  rw [bal_nil]
  by_cases h : validD b v y
  · rw [ite_eq_left (q.mpr h),ite_eq_left h]
  · rw [ite_eq_right (mt q.mp h),ite_eq_right h]
theorem mod_class (k d : Nat) (en : n=k*d) (i : Fin n) :
    (i+Fin.ofNat n d).val%d=i.val%d := by
  change ((i.val + d%n)%n)%d=i.val%d
  rw [Nat.add_mod_mod,Nat.mod_mod_of_dvd _ (show d∣n from ⟨k,by rw [en,Nat.mul_comm]⟩),
    Nat.add_mod_right]
theorem position_multiple (k d : Nat) (en : n=k*d) (hd : 2≤d)
    (v : Fin n) (y : Profile n) (hv : validD (Fin.ofNat n d) v y) : v.val%d=0 := by
  let b := Fin.ofNat n d
  let F : Profile n := fun i => if i.val%d=0 then 1 else 0
  have h (x : Fin n) : S (fun i => hit x i * F i) = F x := by
    have e (i) : hit x i=hit i x := by unfold hit; grind
    simp only [e]
    exact pick x F
  have r : S (fun i => y (i+inv b) * F i) = S (fun i => y i*F i) := by
    rw [← shift b (fun i => y (i+inv b)*F i)]
    have q (i : Fin n) : F (i+b) = F i := by simp only [F,b,mod_class k d en]
    simp only [cancel,q]
  have p : S (fun i => drift b y i * F i) = S (fun i => needD b v i * F i) := by
    simp only [hv,b]
  simp only [drift,needD,Int.sub_mul,Int.add_mul,sadd,ssub,h,r] at p
  have z : F 0 = 1 := by simp [F]
  have t : F (b+1) = 0 := by
    have hn : n≥2 := by
      have : 0<n := Nat.pos_of_ne_zero (NeZero.ne n)
      have : 0<k := by
        by_cases h : k=0
        · rw [h,Nat.zero_mul] at en
          omega
        omega
      have := Nat.mul_le_mul_right d (show 1 ≤ k from this)
      rw [Nat.one_mul] at this
      omega
    have e : (1:Fin n).val = 1 := Nat.mod_eq_of_lt hn
    rw [comm]
    simp [F,b,mod_class k d en,e,Nat.mod_eq_of_lt (show 1<d by omega)]
  rw [z,t] at p
  by_cases hn : v.val%d=0
  · exact hn
  have q : F v=0 := by simp [F,hn]
  have l : 0 ≤ F (v+1) := by unfold F; split <;> omega
  omega
def gridD (n d j u : Nat) [NeZero n] := Fin.ofNat n (j*d+u)
theorem grid_val (k d j u : Nat) (en : n=k*d) (hj : j<k) (hu : u<d) :
    (gridD n d j u).val=j*d+u := by
  apply Nat.mod_eq_of_lt
  have h := Nat.mul_le_mul_right d (show j+1≤k by omega)
  rw [Nat.succ_mul] at h
  omega
theorem grid_repr (k d : Nat) (en : n=k*d) (hd : 0<d) (v : Fin n) :
    v.val/d<k ∧ v.val%d<d ∧ gridD n d (v.val/d) (v.val%d) = v := by
  refine ⟨(Nat.div_lt_iff_lt_mul hd).mpr (by rw [← en]; exact v.isLt),Nat.mod_lt _ hd,?_⟩
  apply Fin.ext
  simp only [gridD,Fin.val_ofNat,Nat.div_add_mod' v.val d,Nat.mod_eq_of_lt v.isLt]
theorem grid_eq (k d j u l w : Nat) (en : n=k*d) (hj : j<k) (hu : u<d)
    (hl : l<k) (hw : w<d) :
    gridD n d j u = gridD n d l w ↔ j=l ∧ u=w := by
  constructor
  · intro h
    have e := congrArg Fin.val h
    rw [grid_val _ _ _ _ en hj hu,grid_val _ _ _ _ en hl hw] at e
    have p : j=l := by
      rcases Nat.lt_trichotomy j l with x|x|x
      · have := Nat.mul_le_mul_right d (show j+1≤l by omega)
        rw [Nat.succ_mul] at this
        omega
      · exact x
      · have := Nat.mul_le_mul_right d (show l+1≤j by omega)
        rw [Nat.succ_mul] at this
        omega
    subst j
    exact ⟨rfl,by omega⟩
  · rintro ⟨rfl,rfl⟩
    rfl
theorem grid_next (d j u : Nat) :
    gridD n d (j+1) u + inv (Fin.ofNat n d) = gridD n d j u := by
  unfold gridD
  rw [Nat.succ_mul,Nat.add_right_comm,← mod_addD,cancel]
theorem grid_wrap (k d u : Nat) (en : n=k*d) :
    gridD n d k u = gridD n d 0 u := by
  unfold gridD
  rw [← en,Nat.zero_mul,Nat.zero_add]
  exact Fin.ext (Nat.add_mod_left _ _)
def rowD (t j u : Nat) : Int :=
  if j=0 then 0 else if u=(if j<t then 1 else 0) then 1 else 0
def extraD (k t : Nat) := if t=k then 0 else t
theorem need_grid (k d t j u : Nat) (en : n=k*d) (hk : 2≤k) (hd : 2≤d)
    (ht : 1≤t ∧ t≤k) (hj : j<k) (hu : u<d) :
    needD (Fin.ofNat n d) (gridD n d (extraD k t) 0) (gridD n d j u) =
    rowD t j u - rowD t (if j=0 then k-1 else j-1) u := by
  have l : extraD k t < k := by unfold extraD; split <;> omega
  have h0 : 0<d := by omega
  have h1 : 1<d := by omega
  have a (v) : gridD n d v 0+1 = gridD n d v 1 := by
    unfold gridD
    rw [Nat.add_zero,plus_one]
  have b : Fin.ofNat n d + 1 = gridD n d 1 1 := by simp [gridD,plus_one]
  have c : (0:Fin n) = gridD n d 0 0 := by simp [gridD]
  rw [needD,a,b,c]
  simp only [hit,grid_eq k d _ _ _ _ en l h0 hj hu,grid_eq k d _ _ _ _ en l h1 hj hu,
    grid_eq k d _ _ _ _ en (show 0<k by omega) h0 hj hu,
    grid_eq k d _ _ _ _ en (show 1<k by omega) h1 hj hu]
  unfold extraD rowD
  grind
theorem solution_grid (k d t : Nat) (en : n=k*d) (hk : 2≤k) (hd : 2≤d)
    (ht : 1≤t ∧ t≤k) (y : Profile n) :
    validD (Fin.ofNat n d) (gridD n d (extraD k t) 0) y ↔
    ∀ j u, j<k → u<d → y (gridD n d j u)=y (gridD n d 0 u)+rowD t j u := by
  constructor
  · intro h j u hj hu
    induction j with
    | zero => simp [rowD]
    | succ j ih =>
      have p := h (gridD n d (j+1) u)
      rw [drift,grid_next,need_grid _ _ _ _ _ en hk hd ht hj hu] at p
      simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at p
      have := ih (by omega)
      omega
  · intro h i
    obtain ⟨hj,hu,p⟩ := grid_repr k d en (by omega) i
    let j := i.val/d
    let u := i.val%d
    suffices drift (Fin.ofNat n d) y (gridD n d j u) =
        needD (Fin.ofNat n d) (gridD n d (extraD k t) 0) (gridD n d j u) by
      rw [show i = gridD n d j u from p.symm]
      exact this
    change j<k at hj
    change u<d at hu
    rw [drift,need_grid _ _ _ _ _ en hk hd ht hj hu,h _ _ hj hu]
    have q : gridD n d j u + inv (Fin.ofNat n d) = gridD n d (if j=0 then k-1 else j-1) u := by
      cases j with
      | zero =>
        rw [← grid_wrap _ _ _ en,ite_eq_left rfl]
        have a := grid_next (n:=n) d (k-1) u
        rwa [Nat.sub_add_cancel (by omega)] at a
      | succ j => simp [grid_next]
    rw [q,h (if j=0 then k-1 else j-1) _ (by split <;> omega) hu]
    omega
theorem grid_sum (k d : Nat) (en : n=k*d) (f : Profile n) :
    S f = sig k (fun j => sig d (fun u => f (gridD n d j u))) := by
  let g := fun j => f (Fin.ofNat n j)
  have a := sig_fin f g (by
    intro i
    unfold g
    rw [show Fin.ofNat n i.val=i from Fin.ext (Nat.mod_eq_of_lt i.isLt)])
  exact a.trans ((congrArg (fun m => sig m g) en).trans (sig_rect k d g))
theorem grid_mass (k d t : Nat) (en : n=k*d) (hk : 2≤k) (hd : 2≤d)
    (y : Profile n) (p : ∀ j u, j<k → u<d → y (gridD n d j u)=y (gridD n d 0 u)+rowD t j u) :
    S y = k * sig d (fun u => y (gridD n d 0 u)) + ((k:Int)-1) := by
  have r (j) : sig d (fun u => rowD t j u) = 1-(if j=0 then 1 else 0) := by
    by_cases e : j=0
    · simp [e,rowD,sig_const]
    · simp only [rowD,e,ite_false,Int.sub_zero]
      apply sig_unit
      split <;> omega
  rw [grid_sum k d en]
  have q (j) (hj : j<k) := sig_congr d (fun u => y (gridD n d j u))
      (fun u => y (gridD n d 0 u)+rowD t j u) (fun u hu => p j u hj hu)
  have a := sig_congr k _ _ q
  rw [a]
  simp only [sig_plus,r,sig_const]
  have z : sig k (fun j => (1:Int)-(if j=0 then 1 else 0)) = (k:Int)-1 := by
    have e := sig_plus k (fun j => (1:Int)-(if j=0 then 1 else 0)) (fun j => if j=0 then 1 else 0)
    simp only [Int.sub_add_cancel,sig_const,sig_unit k 0 (by omega),Int.mul_one] at e
    omega
  rw [z]
def modelD (n d t z : Nat) : Profile n :=
  fun v => (if v.val%d=z then 1 else 0) + rowD t (v.val/d) (v.val%d)
theorem model_grid (k d t z j u : Nat) (en : n=k*d) (hj : j<k) (hu : u<d) :
    modelD n d t z (gridD n d j u) = (if u=z then 1 else 0)+rowD t j u := by
  unfold modelD
  rw [grid_val _ _ _ _ en hj hu,Nat.add_comm (j*d) u,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hu,
    Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hu,Nat.zero_add]
theorem model_sol (k d t z : Nat) (en : n=k*d) (hk : 2≤k) :
    ∀ j u, j<k → u<d → modelD n d t z (gridD n d j u) =
      modelD n d t z (gridD n d 0 u)+rowD t j u := by
  intro j u hj hu
  rw [model_grid _ _ _ _ _ _ en hj hu,model_grid _ _ _ _ _ _ en (by omega) hu]
  simp [rowD]
theorem model_mass (k d t z : Nat) (en : n=k*d) (hk : 2≤k) (hd : 2≤d) (hz : z<d) :
    S (modelD n d t z) = ((2*k-1:Nat):Int) := by
  rw [grid_mass k d t en hk hd _ (model_sol _ _ _ _ en hk)]
  have p := sig_congr d (fun u => modelD n d t z (gridD n d 0 u)) (fun u => if u=z then 1 else 0)
    (by intro u hu; rw [model_grid _ _ _ _ _ _ en (by omega) hu]; simp [rowD])
  rw [p,sig_unit _ _ hz,Int.mul_one]
  omega
theorem model_unique (k d t z w : Nat) (en : n=k*d) (hk : 2≤k) (hz : z<d)
    (e : modelD n d t z = modelD n d t w) : z=w := by
  have p := congrFun e (gridD n d 0 z)
  rw [model_grid _ _ _ _ _ _ en (by omega) hz,model_grid _ _ _ _ _ _ en (by omega) hz] at p
  grind
omit [NeZero n] in
theorem one_position (u : Profile n) (p : ∀ i, 0≤u i) (e : S u=1) :
    ∃ z, ∀ i, u i=hit z i := by
  have a : ∃ z, 0<u z := by
    by_cases q : ∃ z, 0<u z
    · exact q
    · have t : u=fun _ => 0 := by
        funext i
        have v : ¬0<u i := fun h => q ⟨i,h⟩
        have := p i
        omega
      rw [t,scon,Int.mul_zero] at e
      contradiction
  obtain ⟨z,hz⟩ := a
  refine ⟨z,fun i => ?_⟩
  have h (v) : 0 ≤ u v - hit z v := by
    have := p v
    unfold hit
    split <;> grind
  have z0 : S (fun v => u v-hit z v)=0 := by rw [ssub,e,hit_sum,Int.sub_self]
  exact Int.sub_eq_zero.mp (vanishes _ h z0 i)
theorem model_all (k d t : Nat) (en : n=k*d) (hk : 2≤k) (hd : 2≤d) (ht : 1≤t ∧ t≤k)
    (y : Profile n) (hy : ∀ i, 0≤y i) (m : S y=((2*k-1:Nat):Int))
    (p : validD (Fin.ofNat n d) (gridD n d (extraD k t) 0) y) :
    ∃ z, z<d ∧ modelD n d t z=y := by
  have h := (solution_grid k d t en hk hd ht y).mp p
  have q := grid_mass k d t en hk hd y h
  let u : Profile d := fun x => y (gridD n d 0 x.val)
  have b : S u=1 := by
    have a := sig_fin u (fun z => y (gridD n d 0 z)) (fun _ => rfl)
    apply Int.eq_of_mul_eq_mul_left (a:=(k:Int)) (by omega)
    rw [a,Int.mul_one]
    omega
  obtain ⟨z,hz⟩ := one_position u (fun _ => hy _) b
  refine ⟨z.val,z.isLt,?_⟩
  funext i
  obtain ⟨hj,hu,hi⟩ := grid_repr k d en (by omega) i
  have r := hz ⟨i.val%d,hu⟩
  change y (gridD n d 0 (i.val%d)) = _ at r
  rw [modelD]
  have a := h _ _ hj hu
  rw [hi,r] at a
  simp only [hit,Fin.ext_iff] at a
  rw [a]
  grind
theorem model_partition (k d t : Nat) (en : n=k*d) (hk : 2≤k) (hd : 2≤d) (ht : 1≤t ∧ t≤k) :
    labels (2*k-1) (fun y : Profile n =>
      if validD (Fin.ofNat n d) (gridD n d (extraD k t) 0) y then 1 else 0) =
    sig d (fun z => allocations (2*k-1) (modelD n d t z)) := by
  unfold allocations
  rw [← labels_sig (2*k-1) d (fun y z => testHist (modelD n d t z) y)]
  apply labels_congr
  intro y hy m
  by_cases h : validD (Fin.ofNat n d) (gridD n d (extraD k t) 0) y
  · rw [ite_eq_left h]
    obtain ⟨z,hz,p⟩ := model_all k d t en hk hd ht y hy m h
    refine Eq.trans (sig_unit d z hz).symm (sig_congr _ _ _ ?_)
    intro w hw
    rw [test_iff]
    by_cases eq : w=z
    · subst w
      simp [p]
    · have a : ¬∀ i, modelD n d t w i=y i :=
        fun q => eq (model_unique k d t w z en hk hw ((funext q).trans p.symm))
      rw [ite_eq_right a,ite_eq_right eq]
  · rw [ite_eq_right h]
    have z (w) : testHist (modelD n d t w) y = 0 := by
      rw [test_iff,ite_eq_right]
      intro q
      apply h
      rw [← funext q]
      exact (solution_grid k d t en hk hd ht _).mpr (model_sol _ _ _ _ en hk)
    simp only [z,sig_const,Int.mul_zero]
omit [NeZero n] in
theorem sig_cycle (k : Nat) (f : Nat → Int) :
    sig k (fun j => f (extraD k (j+1))) = sig k f := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [sig_succ]
    have a := sig_congr k (fun j => f (extraD (k+1) (j+1))) (fun j => f (j+1))
      (by intro i hi; simp [extraD,show i≠k by omega])
    rw [a,show extraD (k+1) (k+1)=0 by simp [extraD],Int.add_comm]
    unfold sig
    rw [List.range_succ_eq_map,tc]
    simp [tot,Function.comp_def]
theorem regular_sum (k d : Nat) (en : n=k*d) (hk : 2≤k) (hd : 2≤d) :
    placements (List.replicate (2*k-1) d) (arc (0:Fin n) (d+1)) =
      sig k (fun j => sig d (fun z => allocations (2*k-1) (modelD n d (j+1) z))) := by
  have m : d+1+(2*k-1)*d=2*n+1 := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_assoc,← en]
    have := Nat.mul_le_mul_right d (show 1 ≤ k by omega)
    rw [Nat.one_mul] at this
    omega
  let f : Profile n := fun v => labels (2*k-1) (fun y =>
    if validD (Fin.ofNat n d) v y then 1 else 0)
  rw [regular_bal _ _ m]
  change S f = _
  have q (j u : Nat) (hj : j<k) (hu : u<d) :
      f (gridD n d j u) = (if u=0 then 1 else 0)*f (gridD n d j 0) := by
    by_cases h : u=0
    · simp [h]
    rw [ite_eq_right h,Int.zero_mul]
    have a (y : Profile n) : ¬validD (Fin.ofNat n d) (gridD n d j u) y := by
      intro p
      have b := position_multiple k d en hd _ _ p
      rw [grid_val k d _ _ en hj hu,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hu] at b
      contradiction
    have z (l : Nat) : labels (n:=n) l (fun _ => 0) = 0 := by
      induction l with
      | zero => rfl
      | succ l ih => simp only [labels,ih,scon,Int.mul_zero]
    simp only [f,a,ite_false,z]
  rw [grid_sum k d en]
  have u (j) (hj : j<k) :
      sig d (fun i => f (gridD n d j i)) = f (gridD n d j 0) := by
    rw [sig_congr d _ _ (fun i hi => q j i hj hi)]
    exact sig_pick d 0 (by omega) (fun _ => f (gridD n d j 0))
  rw [sig_congr k _ _ u,← sig_cycle]
  apply sig_congr
  intro j hj
  exact model_partition _ _ _ en hk hd (by omega)
def dupD (k t z : Nat) : Nat := if z=0 then k-t else if z=1 then t-1 else 0
omit [NeZero n] in
theorem row_count (k t z : Nat) (ht : 0<t) :
    sig k (fun j => rowD t j z) =
    (if z=0 then ((k-t:Nat):Int) else if z=1 then ((min k t-1:Nat):Int) else 0) := by
  induction k with
  | zero => simp [sig_zero]
  | succ k ih =>
    rw [sig_succ,ih,rowD]
    grind
theorem model_doubles (k d t z : Nat) (en : n=k*d) (_hd : 2≤d) (ht : 1≤t ∧ t≤k) (hz : z<d) :
    doubles (modelD n d t z) = dupD k t z := by
  unfold doubles
  rw [grid_sum k d en]
  have a (j) (hj : j<k) :
      sig d (fun u => if modelD n d t z (gridD n d j u)=2 then (1:Int) else 0) = rowD t j z := by
    refine Eq.trans (sig_congr d _ (fun u => (if u=z then 1 else 0)*rowD t j z) ?_)
      (sig_pick d z hz (fun _ => rowD t j z))
    intro u hu
    have q := model_grid k d t z j u en hj hu
    rw [q]
    unfold rowD
    grind
  rw [sig_congr k _ _ a,row_count k t z ht.1,Nat.min_eq_right ht.2]
  unfold dupD
  split <;> first | rfl | split <;> rfl
theorem model_scaled (k d t z : Nat) (en : n=k*d) (hk : 2≤k) (hd : 2≤d)
    (ht : 1≤t ∧ t≤k) (hz : z<d) :
    (2:Int)^k * allocations (2*k-1) (modelD n d t z) =
      (2:Int)^(k-dupD k t z) * (factorial (2*k-1):Int) := by
  have hu (v) : 0 ≤ modelD n d t z v ∧ modelD n d t z v ≤ 2 := by
    unfold modelD rowD
    grind
  have e := allocations_scaled _ _ hu (model_mass k d t z en hk hd hz)
  rw [model_doubles _ _ _ _ en hd ht hz,Int.toNat_natCast] at e
  rw [← e,← Int.mul_assoc,← Int.pow_add,Nat.sub_add_cancel]
  unfold dupD
  grind
omit [NeZero n] in
theorem scaled_column (k d t : Nat) (hd : 2≤d) (ht : 1≤t ∧ t≤k) :
    sig d (fun z => (2:Int)^(k-dupD k t z)) =
    (2:Int)^t + 2^(k-(t-1)) + ((d:Int)-2)*2^k := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hd
  induction l with
  | zero =>
    simp only [sig_succ,sig_zero,dupD]
    simp [show k-(k-t)=t by omega]
  | succ l ih =>
    rw [← Nat.add_assoc 2 l 1,sig_succ,ih (by omega)]
    have l : dupD k t (2+l)=0 := by unfold dupD; grind
    rw [l,Nat.sub_zero]
    grind
omit [NeZero n] in
theorem geo_forward (k : Nat) :
    sig k (fun j => (2:Int)^(j+1)) = 2*(2^k-1) := by
  induction k with
  | zero => simp [sig_zero]
  | succ k ih => rw [sig_succ,ih,Int.pow_succ]; omega
omit [NeZero n] in
theorem geo_backward (k : Nat) :
    sig k (fun j => (2:Int)^(k-j)) = 2*(2^k-1) := by
  induction k with
  | zero => simp [sig_zero]
  | succ k ih =>
    rw [sig_succ]
    have h (j) (hj : j<k) : (2:Int)^(k+1-j) = 2*2^(k-j) := by
      rw [show k+1-j=k-j+1 by omega,Int.pow_succ,Int.mul_comm]
    rw [sig_congr k _ _ h,sig_times,ih,show k+1-k=1 by omega,Int.pow_one,Int.pow_succ]
    omega
omit [NeZero n] in
theorem scaled_cols (k d j : Nat) (hd : 2≤d) (hj : j<k) (c : Int) :
    sig d (fun z => (2:Int)^(k-dupD k (j+1) z)*c) =
    c * (2^(j+1) + 2^(k-j) + ((d:Int)-2)*2^k) := by
  have q := scaled_column k d (j+1) hd (by omega)
  rw [Nat.add_sub_cancel] at q
  simp only [Int.mul_comm _ c,sig_times,q]
theorem regular_formula (k d : Nat) (en : n=k*d) (hk : 2≤k) (hd : 2≤d) :
    (2:Int)^k * placements (List.replicate (2*k-1) d) (arc (0:Fin n) (d+1)) =
      (factorial (2*k-1):Int) * (k*((d:Int)-2)*2^k+4*(2^k-1)) := by
  rw [regular_sum k d en hk hd,← sig_times]
  have h (j) (hj : j<k) :
      (2:Int)^k * sig d (fun z => allocations (2*k-1) (modelD n d (j+1) z)) =
      (factorial (2*k-1):Int) * (2^(j+1)+2^(k-j)+((d:Int)-2)*2^k) := by
    rw [← sig_times]
    refine Eq.trans (sig_congr d _ _ (fun z hz =>
      model_scaled k d (j+1) z en hk hd (by omega) hz)) ?_
    exact scaled_cols _ _ _ hd hj _
  rw [sig_congr k _ _ h,sig_times,sig_plus,sig_plus,geo_forward,geo_backward,sig_const]
  grind
def shortIds (k : Nat) := List.range' 2 (2*k-1)
def idLength (n d x : Nat) := if x=0 then n-1 else if x=1 then d+1 else d
def idWeight (n d : Nat) (U : List Nat) := (U.map (idLength n d)).sum
theorem long_bounds (n k d : Nat) (en : n=k*d) (hk : 2≤k) (hd : 2≤d) (x : Nat) :
    d ≤ idLength n d x ∧ idLength n d x < n := by
  have := Nat.mul_le_mul_right d hk
  unfold idLength
  grind
theorem nonempty_lower (n k d : Nat) (en : n=k*d) (hk : 2≤k) (hd : 2≤d)
    (U : List Nat) (ne : U ≠ []) : d ≤ idWeight n d U := by
  cases U with
  | nil => contradiction
  | cons x xs =>
    simp only [idWeight,List.map_cons,List.sum_cons]
    have := long_bounds n k d en hk hd x
    omega
theorem perm_sumD (a b : List Nat) (p : a.Perm b) : a.sum = b.sum := by
  induction p <;> simp_all only [List.sum_cons] <;> omega
theorem no_partD (n k d : Nat) (en : n=k*d) (hk : 2≤k) (hd : 2≤d)
    (U : List Nat) (w : idWeight n d U=n) : 0 ∉ U := by
  intro h
  have e := (List.perm_cons_erase h).map (idLength n d)
  unfold idWeight at w
  rw [perm_sumD _ _ e,List.map_cons,List.sum_cons] at w
  have := Nat.mul_le_mul_right d hk
  have l : idWeight n d (U.erase 0)=1 := by
    unfold idWeight
    simp only [idLength,ite_true] at w ⊢
    omega
  have p : U.erase 0 ≠ [] := by
    intro q
    simp [q,idWeight] at l
  have := nonempty_lower _ _ _ en hk hd _ p
  omega
theorem no_threeD (n k d : Nat) (en : n=k*d) (hk : 2≤k) (hd : 2≤d)
    (A B C : List Nat) (p : (A++B++C).Perm (0::1::shortIds k))
    (a : idWeight n d A=n) (b : idWeight n d B=n) : idWeight n d C ≠ n := by
  intro c
  have h := p.mem_iff.mpr (show 0 ∈ 0::1::shortIds k by simp)
  simp [no_partD _ _ _ en hk hd A a,no_partD _ _ _ en hk hd B b,no_partD _ _ _ en hk hd C c] at h
theorem singleton_budget (ps : List (List Nat)) (ne : ∀ u ∈ ps, u ≠ []) :
    ps.length ≤ ps.flatten.length ∧
    (ps.length = ps.flatten.length → ∀ u ∈ ps, u.length = 1) := by
  induction ps with
  | nil => simp
  | cons u us ih =>
    have p := List.length_pos_iff.mpr (ne u (by simp))
    obtain ⟨a,b⟩ := ih (fun v h => ne v (by simp [h]))
    simp only [List.length_cons,List.flatten_cons,List.length_append]
    refine ⟨by omega,?_⟩
    intro e v g
    rcases List.mem_cons.mp g with rfl|h
    · omega
    · exact b (by omega) v h
theorem last_shape (n k d j : Nat) (en : n=k*d) (hk : 2≤k) (hd : 2≤d)
    (H L : List Nat) (ps : List (List Nat)) (p : (H++L++ps.flatten).Perm (0::1::shortIds k))
    (ne : L ≠ []) (nep : ∀ u ∈ ps, u ≠ []) (e : ps.length=2*j)
    (h : idWeight n d H = idWeight n d L+n) :
    j+1 ≤ k ∧ (j+1=k → H.Perm [0,1] ∧ L.length=1 ∧ ∀ u ∈ ps, u.length=1) := by
  have m := nonempty_lower n k d en hk hd _ ne
  have a := p.length_eq
  simp only [shortIds,List.length_append,List.length_cons,List.length_range'] at a
  have l := List.length_pos_iff.mpr ne
  obtain ⟨q,r⟩ := singleton_budget ps nep
  have lower : 2≤H.length := by
    cases H with
    | nil => change 0 = _ at h; omega
    | cons x xs =>
      cases xs with
      | nil => simp [idWeight] at h; have := long_bounds n k d en hk hd x; omega
      | cons => simp
  refine ⟨by omega,fun top => ⟨?_,by omega,r (by omega)⟩⟩
  have l2 : H.length=2 := by omega
  have ex : ∃ x y, H=[x,y] := by
    match H with
    | [] => contradiction
    | [_] => contradiction
    | [x,y] => exact ⟨x,y,rfl⟩
    | _::_::_::_ => simp at l2
  obtain ⟨x,y,eq⟩ := ex
  subst H
  have nd : (0::1::shortIds k).Nodup := by
    simp [shortIds,List.mem_range',List.nodup_range']
    constructor <;> intro <;> omega
  have nd' := p.nodup_iff.mpr nd
  have xy : x≠y := by
    simp only [List.cons_append,List.nodup_cons,List.mem_cons,not_or] at nd'
    exact nd'.1.1
  simp only [idWeight,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil, Nat.add_zero] at h
  have e' : n+d ≤ idLength n d x + idLength n d y := by
    unfold idWeight at m
    omega
  have b : x=0 ∧ y=1 ∨ x=1 ∧ y=0 := by
    have := Nat.mul_le_mul_right d hk
    unfold idLength at e'
    clear h m
    grind only
  rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .refl _
  · exact .swap _ _ _
def mateList : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _+1, [] => []
  | j+1, x::xs => xs.flatMap fun y => (mateList j (xs.erase y)).map (fun l => x::y::l)
def mateNum : Nat → Nat
  | 0 => 1
  | j+1 => (2*j+1)*mateNum j
theorem mate_perm (j : Nat) (xs l : List Nat) (m : xs.length=2*j) (h : l ∈ mateList j xs) :
    l.Perm xs := by
  induction j generalizing xs l with
  | zero =>
    simp [mateList] at h
    have e : xs=[] := List.length_eq_zero_iff.mp (by omega)
    simp [h,e]
  | succ j ih =>
    cases xs with
    | nil => simp [mateList] at h
    | cons x xs =>
      rw [List.length_cons] at m
      simp only [mateList,List.mem_flatMap,List.mem_map] at h
      obtain ⟨y,p,l,q,rfl⟩ := h
      have e := ih (xs.erase y) l (by rw [List.length_erase_of_mem p]; omega) q
      exact .cons x ((e.cons y).trans (List.perm_cons_erase p).symm)
theorem mate_size (j : Nat) (xs : List Nat) (m : xs.length=2*j) :
    (mateList j xs).length = mateNum j := by
  induction j generalizing xs with
  | zero => rfl
  | succ j ih =>
    cases xs with
    | nil => simp at m
    | cons x xs =>
      rw [List.length_cons] at m
      let g (y : Nat) := (mateList j (xs.erase y)).map (fun l => x::y::l)
      have e (ys : List Nat) (h : ∀ y ∈ ys, y ∈ xs) :
          (ys.flatMap g).length=ys.length*mateNum j := by
        induction ys with
        | nil => simp
        | cons y ys hy =>
          have p := h y (by simp)
          have a : (g y).length=mateNum j := by
            unfold g
            rw [List.length_map]
            apply ih
            rw [List.length_erase_of_mem p]
            omega
          rw [List.flatMap_cons,List.length_append,a,hy (fun z u => h z (by simp [u])),
              List.length_cons,Nat.succ_mul,Nat.add_comm]
      rw [mateList,mateNum,e xs (fun _ h => h),show xs.length=2*j+1 by omega]
theorem mate_nodup (j : Nat) (xs : List Nat) (nd : xs.Nodup) : (mateList j xs).Nodup := by
  induction j generalizing xs with
  | zero => simp [mateList]
  | succ j ih =>
    cases xs with
    | nil => simp [mateList]
    | cons x xs =>
      have q := (List.nodup_cons.mp nd).2
      let g (y : Nat) := (mateList j (xs.erase y)).map (fun l => x::y::l)
      have u (y) : (g y).Nodup := by
        letI : LawfulBEq Nat := {
          rfl := by intro a; exact decide_eq_true (Eq.refl a)
          eq_of_beq := by intro a b h; exact of_decide_eq_true h }
        suffices ∀ z : List (List Nat), z.Nodup → (z.map (fun l => x::y::l)).Nodup from
          this _ (ih _ (q.erase y))
        intro z a
        induction z with
        | nil => exact List.nodup_nil
        | cons t ts ht =>
          obtain ⟨p,r⟩ := List.nodup_cons.mp a
          rw [List.map_cons]
          refine List.nodup_cons.mpr ⟨?_,ht r⟩
          intro mem
          obtain ⟨l,hl,he⟩ := List.mem_map.mp mem
          cases he
          exact p hl
      have v (ys : List Nat) (p : ys.Nodup) : (ys.flatMap g).Nodup := by
        induction ys with
        | nil => simp
        | cons y ys hy =>
          obtain ⟨r,s⟩ := List.nodup_cons.mp p
          rw [List.flatMap_cons]
          have a := hy s
          have b := u y
          have d (l) (h : l ∈ g y) : l ∉ ys.flatMap g := by
            intro q
            simp only [g,List.mem_flatMap,List.mem_map] at h q
            obtain ⟨t,_,rfl⟩ := h
            obtain ⟨z,m,t',_,eq⟩ := q
            cases eq
            exact r m
          have app (l : List (List Nat)) (e : l.Nodup)
              (dis : ∀ i ∈ l, i ∉ ys.flatMap g) : (l++ys.flatMap g).Nodup := by
            induction l with
            | nil => exact a
            | cons t ts ht =>
              obtain ⟨p',r'⟩ := List.nodup_cons.mp e
              rw [List.cons_append]
              refine List.nodup_cons.mpr ⟨?_,ht r' (fun z hz => dis z (List.mem_cons_of_mem _ hz))⟩
              intro h
              exact (List.mem_append.mp h).elim p' (dis t List.mem_cons_self)
          exact app _ b d
      exact v xs q
def togetherD (a b : Nat) : List Nat → Prop
  | x::y::xs => (a=x ∧ b=y ∨ a=y ∧ b=x) ∨ togetherD a b xs
  | _ => False
def sameMate (u v : List Nat) := ∀ a b, togetherD a b u ↔ togetherD a b v
theorem extract_mate (j x : Nat) (l : List Nat) (e : l.length=2*j) (hx : x ∈ l) :
    ∃ y u, l.Perm (x::y::u) ∧ sameMate l (x::y::u) := by
  induction j generalizing l with
  | zero => simp [List.length_eq_zero_iff.mp (show l.length=0 by omega)] at hx
  | succ j ih =>
    match l with
    | [] => contradiction
    | [_] => simp at e; omega
    | a::b::l =>
      rcases List.mem_cons.mp hx with rfl|h
      · exact ⟨b,l,.refl _,fun _ _ => Iff.rfl⟩
      rcases List.mem_cons.mp h with rfl|p
      · exact ⟨a,l,.swap _ _ _,by intro u v; simp only [togetherD]; grind⟩
      obtain ⟨y,t,q,r⟩ := ih l (by simp at e; omega) p
      refine ⟨y,a::b::t,?_,?_⟩
      · apply List.Perm.trans ((q.cons b).cons a)
        exact (List.perm_append_comm (l₁:=[a,b]) (l₂:=[x,y])).append_right t
      · intro u v
        rw [togetherD,r]
        simp only [togetherD]
        grind
theorem mate_complete (j : Nat) (xs l : List Nat) (m : xs.length=2*j) (p : l.Perm xs) :
    ∃ v ∈ mateList j xs, sameMate l v := by
  induction j generalizing xs l with
  | zero =>
    have e := p.length_eq
    have q := List.length_eq_zero_iff.mp (show l.length=0 by omega)
    exact ⟨[],by simp [mateList],by rw [q]; exact fun _ _ => Iff.rfl⟩
  | succ j ih =>
    cases xs with
    | nil => simp at m
    | cons x xs =>
      obtain ⟨y,u,q,r⟩ := extract_mate _ x l (p.length_eq.trans m) (p.mem_iff.mpr (by simp))
      have a := (q.symm.trans p).cons_inv
      have h := a.mem_iff.mp (show y ∈ y::u by simp)
      have s := (a.trans (List.perm_cons_erase h)).cons_inv
      rw [List.length_cons] at m
      obtain ⟨v,hv,g⟩ := ih _ u (by rw [List.length_erase_of_mem h]; omega) s
      refine ⟨x::y::v,?_,?_⟩
      · rw [mateList]
        exact List.mem_flatMap.mpr ⟨y,h,List.mem_map.mpr ⟨v,hv,rfl⟩⟩
      · intro a b
        rw [r,togetherD,togetherD,g]
theorem together_mem (x y : Nat) (xs : List Nat) (e : togetherD x y xs) :
    x ∈ xs ∧ y ∈ xs := by
  match xs with
  | [] => contradiction
  | [_] => contradiction
  | a::b::xs =>
    rw [togetherD] at e
    rcases e with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|h
    · simp
    · simp
    · obtain ⟨u,v⟩ := together_mem x y xs h
      simp [u,v]
theorem mate_unique (j : Nat) (xs u v : List Nat) (m : xs.length=2*j) (q : xs.Nodup)
    (hu : u ∈ mateList j xs) (hv : v ∈ mateList j xs) (p : sameMate u v) : u=v := by
  induction j generalizing xs u v with
  | zero => simp [mateList] at hu hv; rw [hu,hv]
  | succ j ih =>
    cases xs with
    | nil => simp at m
    | cons x xs =>
      simp only [mateList,List.mem_flatMap,List.mem_map] at hu hv
      obtain ⟨y,hy,u,hu,rfl⟩ := hu
      obtain ⟨z,hz,v,hv,rfl⟩ := hv
      obtain ⟨hx,nd⟩ := List.nodup_cons.mp q
      rw [List.length_cons] at m
      have h (w) (hw : w ∈ xs) (t : List Nat) (ht : t ∈ mateList j (xs.erase w)) : x ∉ t := by
        intro a
        have e := mate_perm _ _ t (by rw [List.length_erase_of_mem hw]; omega) ht
        exact hx ((nd.mem_erase_iff.mp (e.mem_iff.mp a)).2)
      have e := (p x y).mp (by simp [togetherD])
      have l : y=z := by
        rw [togetherD] at e
        rcases e with (a|a)|a
        · exact a.2
        · exact False.elim (hx (a.2 ▸ hy))
        · exact False.elim (h _ hz _ hv (together_mem _ _ _ a).1)
      subst z
      have a := h _ hy _ hu
      have b := h _ hy _ hv
      have r : sameMate u v := by
        intro i l
        have eq := p i l
        rw [togetherD,togetherD] at eq
        by_cases w : (i=x ∧ l=y ∨ i=y ∧ l=x)
        · have f (t : List Nat) (ht : x ∉ t) : ¬togetherD i l t := by
            intro d
            have := together_mem _ _ _ d
            grind
          exact iff_of_false (f u a) (f v b)
        · simpa only [w,false_or] using eq
      rw [ih _ _ _ (by rw [List.length_erase_of_mem hy]; omega) (nd.erase y) hu hv r]
theorem last_code (n k d : Nat) (en : n=k*d) (hk : 2≤k) (hd : 2≤d)
    (H L : List Nat) (ps : List (List Nat)) (p : (H++L++ps.flatten).Perm (0::1::shortIds k))
    (ne : L ≠ []) (nep : ∀ u ∈ ps, u ≠ []) (e : ps.length=2*(k-1))
    (h : idWeight n d H = idWeight n d L+n) :
    H.Perm [0,1] ∧ (∀ u ∈ ps, u.length=1) ∧ ∃ x ∈ shortIds k, L=[x] ∧
      ∃ v ∈ mateList (k-1) ((shortIds k).erase x), sameMate ps.flatten v := by
  obtain ⟨q,l,r⟩ := (last_shape _ _ _ _ en hk hd _ _ _ p ne nep e h).2 (by omega)
  have ex : ∃ x, L=[x] := by
    match L with
    | [] => contradiction
    | [x] => exact ⟨x,rfl⟩
    | _::_::_ => simp at l
  obtain ⟨x,rfl⟩ := ex
  have u := ((((q.symm.append_right [x]).append_right ps.flatten).trans p))
  have a : (x::ps.flatten).Perm (shortIds k) := u.cons_inv.cons_inv
  have b := a.mem_iff.mp (show x ∈ x::ps.flatten by simp)
  have c := (a.trans (List.perm_cons_erase b)).cons_inv
  refine ⟨q,r,x,b,rfl,mate_complete _ _ _ ?_ c⟩
  rw [List.length_erase_of_mem b,shortIds,List.length_range']
  omega
theorem last_real (n k d : Nat) (en : n=k*d) (hk : 2≤k) (hd : 2≤d)
    (x : Nat) (hx : x ∈ shortIds k) (l : List Nat)
    (hl : l ∈ mateList (k-1) ((shortIds k).erase x)) :
    (0::1::x::l).Perm (0::1::shortIds k) ∧ l.length=2*(k-1) ∧
    idWeight n d [0,1] = idWeight n d [x]+n ∧ ∀ i ∈ l, idWeight n d [i]=d := by
  have p : ((shortIds k).erase x).length=2*(k-1) := by
    rw [List.length_erase_of_mem hx,shortIds,List.length_range']
    omega
  have a := mate_perm _ _ _ p hl
  have b := (a.cons x).trans (List.perm_cons_erase hx).symm
  have w (i) (h : i ∈ shortIds k) : idWeight n d [i]=d := by
    simp [shortIds,List.mem_range'] at h
    obtain ⟨z,_,rfl⟩ := h
    simp [idWeight,idLength]
    grind
  refine ⟨(b.cons 1).cons 0,a.length_eq.trans p,?_,fun i hi => w i (b.mem_iff.mp (by simp [hi]))⟩
  have := Nat.mul_le_mul_right d hk
  rw [w _ hx]
  simp [idWeight,idLength]
  omega
def Wlast (x : Nat) (l : List Nat) :=
  factorial [0,1].length * factorial [x].length * (l.map (fun i => factorial [i].length)).prod
theorem Wlast_two (x : Nat) (l : List Nat) : Wlast x l=2 := by
  unfold Wlast
  have q : (l.map (fun i => factorial [i].length)).prod = 1 := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.map_cons,List.prod_cons,ih]; rfl
  rw [q]
  rfl
def topSumD (k : Nat) := ((shortIds k).map fun x =>
  ((mateList (k-1) ((shortIds k).erase x)).map (Wlast x)).sum).sum
theorem top_weight (k : Nat) (hk : 2≤k) : topSumD k = (2*k-1)*(mateNum (k-1)*2) := by
  have q (x) (l : List (List Nat)) :
      (l.map (Wlast x)).sum = l.length*2 := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons,List.sum_cons,Wlast_two,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  let F (x : Nat) := ((mateList (k-1) ((shortIds k).erase x)).map (Wlast x)).sum
  have a (xs : List Nat) (h : ∀ x ∈ xs, x ∈ shortIds k) :
      (xs.map F).sum=xs.length*(mateNum (k-1)*2) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have z : F x=mateNum (k-1)*2 := by
        unfold F
        rw [q,mate_size]
        rw [List.length_erase_of_mem (h x (by simp)),shortIds,List.length_range']
        omega
      rw [List.map_cons,List.sum_cons,z,ih (by intro y hy; exact h y (by simp [hy])),
        List.length_cons,Nat.succ_mul,Nat.add_comm]
  exact (a _ (fun _ h => h)).trans (by rw [shortIds,List.length_range'])
theorem mate_factor (j : Nat) : 2^j * factorial j * mateNum j = factorial (2*j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.pow_succ,factorial,mateNum,show 2*(j+1)=2*j+1+1 by omega,factorial,factorial]
    rw [← ih]
    grind
def lastTermD (k : Nat) : Int := (-1:Int)^k * factorial (k-1) * topSumD k
theorem last_term (k : Nat) (hk : 2≤k) :
    (2:Int)^(k-2) * lastTermD k = (-1:Int)^k * factorial (2*k-1) := by
  have f : 2^(k-2) * factorial (k-1) * topSumD k = factorial (2*k-1) := by
    rw [top_weight _ hk]
    have p := mate_factor (k-1)
    rw [show k-1=k-2+1 by omega,Nat.pow_succ] at p
    have q : factorial (2*k-1) = (2*k-1)*factorial (2*(k-1)) := by
      have a := congrArg factorial (show 2*k-1=2*(k-1)+1 by omega)
      rw [a,factorial]
      rw [show 2*(k-1)+1=2*k-1 by omega]
    rw [q,show k-1=k-2+1 by omega,← p]
    grind
  rw [lastTermD,← f,Int.natCast_mul,Int.natCast_mul,Int.natCast_pow]
  grind
theorem last_nonzero (k : Nat) (hk : 2≤k) : lastTermD k ≠ 0 := by
  have h (j : Nat) : 0<factorial j := by
    induction j with
    | zero => decide
    | succ j ih => rw [factorial]; exact Nat.mul_pos (Nat.succ_pos _) ih
  have p := last_term k hk
  intro e
  rw [e,Int.mul_zero] at p
  exact (Int.mul_ne_zero (Int.pow_ne_zero (by decide)) (by have := h (2*k-1); omega)) p.symm
end Circle
namespace Circle
variable {n : Nat} [NeZero n]
abbrev jumpT (x : Fin n) (a : Nat) := x + Fin.ofNat n a
def farT (n s a : Nat) := 2*s<a ∧ a+s<n
def arcT (s : Nat) (x : Fin n) (a : Nat) (y : Fin n) :=
  ∃ g ≤ s, jumpT x a=jumpT y g
def ringT (s : Nat) (x : Fin n) (a : Nat) (y : Fin n) (b : Nat) (z : Fin n) (c : Nat)
    (w : Fin n) (d : Nat) :=
  ∃ i j k l : Nat, i+j+k+l=s ∧ jumpT x a=jumpT y j ∧ jumpT y b=jumpT z k ∧
    jumpT z c=jumpT w l ∧ jumpT w d=jumpT x i
def twinT (s : Nat) (x : Fin n) (a : Nat) (y : Fin n) (b : Nat) (z : Fin n) (c : Nat)
    (w : Fin n) (d : Nat) :=
  ∃ i j k l : Nat, i+j+k+l=s ∧ jumpT x a=jumpT y j ∧ jumpT y b=jumpT x i ∧
    jumpT z c=jumpT w l ∧ jumpT w d=jumpT z k
theorem jump_add (x : Fin n) (a b : Nat) : jumpT (jumpT x a) b=jumpT x (a+b) := by
  unfold jumpT
  rw [assoc,mod_addD]
theorem jump_comm (x : Fin n) (a b : Nat) :
    jumpT (jumpT x a) b=jumpT (jumpT x b) a := by rw [jump_add,jump_add,Nat.add_comm]
theorem jump_eq (x : Fin n) (a b : Nat) (h : jumpT x a=jumpT x b) : a%n=b%n := by
  have e : Fin.ofNat n a = Fin.ofNat n b := by
    unfold jumpT at h
    rw [comm x,comm x] at h
    exact ((move _ _ _).mp h).trans (cancel _ _)
  exact congrArg Fin.val e
theorem jump_cancel (x : Fin n) (a b : Nat) (ha : a<n) (hb : b<n)
    (h : jumpT x a=jumpT x b) : a=b := by
  have e := jump_eq x a b h
  rwa [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at e
theorem no_fixedT (s a : Nat) (ha : farT n s a) (x : Fin n) : ¬arcT s x a x := by
  rintro ⟨u,h,e⟩
  unfold farT at ha
  have := jump_cancel _ _ _ (by omega) (by omega) e
  omega
theorem separateT (s a b : Nat) (hb : farT n s b) (x y z : Fin n)
    (p : arcT s x a y) (q : arcT s x a z) (r : arcT s y b z) : False := by
  obtain ⟨u,hu,eq⟩ := p
  obtain ⟨v,hv,ef⟩ := q
  obtain ⟨t,ht,eg⟩ := r
  have e : jumpT z (t+u) = jumpT z (v+b) := by
    rw [← jump_add,← eg,jump_comm,← eq,ef,jump_add]
  unfold farT at hb
  have := jump_cancel _ _ _ (by omega) (by omega) e
  omega
theorem loopT (s a b : Nat) (ha : farT n s a) (hb : farT n s b)
    (x y : Fin n) (i j : Nat) (hi : i≤s) (hj : j≤s)
    (p : jumpT x a=jumpT y j) (q : jumpT y b=jumpT x i) :
    a+b=n+(i+j) := by
  have e : jumpT x (a+b)=jumpT x (i+j) := by
    rw [← jump_add,p,jump_comm,q,jump_add]
  have u := jump_eq x _ _ e
  unfold farT at ha hb
  rw [Nat.mod_eq_of_lt (show i+j<n by omega)] at u
  by_cases l : a+b<n
  · rw [Nat.mod_eq_of_lt l] at u
    omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at u
  omega
theorem splitT (s a b c d : Nat) (mass_eq : a+b+c+d=2*n+s)
    (ha : farT n s a) (hb : farT n s b) (hc : farT n s c) (hd : farT n s d)
    (x y z w : Fin n) (p : arcT s x a y) (q : arcT s y b x)
    (r : arcT s z c w) (u : arcT s w d z) : n ≤ a+b ∧ a+b≤n+s := by
  obtain ⟨j,hj,f⟩ := p
  obtain ⟨i,hi,g⟩ := q
  obtain ⟨l,hl,h⟩ := r
  obtain ⟨k,hk,a'⟩ := u
  have := loopT _ _ _ ha hb x y i j hi hj f g
  have := loopT _ _ _ hc hd z w k l hk hl h a'
  omega
theorem ring_arcs (s a b c d : Nat) (x y z w : Fin n) (p : ringT s x a y b z c w d) :
    arcT s x a y ∧ arcT s y b z ∧ arcT s z c w ∧ arcT s w d x := by
  obtain ⟨i,j,k,l,m,e,f,g,h⟩ := p
  exact ⟨⟨j,by omega,e⟩,⟨k,by omega,f⟩,⟨l,by omega,g⟩,⟨i,by omega,h⟩⟩
theorem twin_arcs (s a b c d : Nat) (x y z w : Fin n) (p : twinT s x a y b z c w d) :
    arcT s x a y ∧ arcT s y b x ∧ arcT s z c w ∧ arcT s w d z := by
  obtain ⟨i,j,k,l,m,e,f,g,h⟩ := p
  exact ⟨⟨j,by omega,e⟩,⟨i,by omega,f⟩,⟨l,by omega,g⟩,⟨k,by omega,h⟩⟩
theorem reverse_splits (s a b c d : Nat) (mass_eq : a+b+c+d=2*n+s)
    (ha : farT n s a) (hb : farT n s b) (hc : farT n s c) (hd : farT n s d)
    (x y z w : Fin n) (p : ringT s x a y b z c w d) (q : ringT s x a w d z c y b) :
    (n ≤ a+b ∧ a+b≤n+s) ∧ (n ≤ a+d ∧ a+d≤n+s) := by
  obtain ⟨p1,p2,p3,p4⟩ := ring_arcs _ _ _ _ _ _ _ _ _ p
  obtain ⟨q1,q2,q3,q4⟩ := ring_arcs _ _ _ _ _ _ _ _ _ q
  exact ⟨splitT _ _ _ _ _ mass_eq ha hb hc hd _ _ _ _ p1 q4 p3 q2,
    splitT _ _ _ _ _ (by omega) ha hd hc hb _ _ _ _ q1 p4 q3 p2⟩
omit [NeZero n] in
theorem perms2 (a b x y : Fin n) :
    [a,b].Perm [x,y] ↔ (a=x ∧ b=y) ∨ (a=y ∧ b=x) := by
  constructor
  · intro p
    have h := p.mem_iff.mp (show a ∈ [a,b] by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact .inl ⟨rfl,by simpa using p.cons_inv⟩
    · exact .inr ⟨rfl,by simpa using (p.trans (.swap _ _ _)).cons_inv⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact .refl _
    · exact .swap _ _ _
omit [NeZero n] in
theorem perms3 (a b c x y z : Fin n) :
    [a,b,c].Perm [x,y,z] ↔
    a=x ∧ [b,c].Perm [y,z] ∨
    a=y ∧ [b,c].Perm [x,z] ∨
    a=z ∧ [b,c].Perm [x,y] := by
  have p0 : [x,y,z].Perm [x,y,z] := List.Perm.refl _
  have p1 : [x,y,z].Perm [y,x,z] := List.Perm.swap _ _ _
  have p2 : [x,y,z].Perm [z,x,y] := ((List.Perm.swap _ _ _).cons _).trans (List.Perm.swap _ _ _)
  constructor
  · intro p
    have h := p.mem_iff.mp (show a ∈ [a,b,c] by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact .inl ⟨rfl,(p.trans p0).cons_inv⟩
    · exact .inr (.inl ⟨rfl,(p.trans p1).cons_inv⟩)
    · exact .inr (.inr (⟨rfl,(p.trans p2).cons_inv⟩))
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩)
    · exact (h.cons _).trans p0.symm
    · exact (h.cons _).trans p1.symm
    · exact (h.cons _).trans p2.symm
omit [NeZero n] in
theorem perms4 (a b c d x y z w : Fin n) :
    [a,b,c,d].Perm [x,y,z,w] ↔
    a=x ∧ [b,c,d].Perm [y,z,w] ∨
    a=y ∧ [b,c,d].Perm [x,z,w] ∨
    a=z ∧ [b,c,d].Perm [x,y,w] ∨
    a=w ∧ [b,c,d].Perm [x,y,z] := by
  have p0 : [x,y,z,w].Perm [x,y,z,w] := List.Perm.refl _
  have p1 : [x,y,z,w].Perm [y,x,z,w] := List.Perm.swap _ _ _
  have p2 : [x,y,z,w].Perm [z,x,y,w] := ((List.Perm.swap _ _ _).cons _).trans (List.Perm.swap _ _ _)
  have p3 : [x,y,z,w].Perm [w,x,y,z] := (((List.Perm.swap _ _ _).cons _).cons _).trans (((List.Perm.swap _ _ _).cons _).trans (List.Perm.swap _ _ _))
  constructor
  · intro p
    have h := p.mem_iff.mp (show a ∈ [a,b,c,d] by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact .inl ⟨rfl,(p.trans p0).cons_inv⟩
    · exact .inr (.inl ⟨rfl,(p.trans p1).cons_inv⟩)
    · exact .inr (.inr (.inl ⟨rfl,(p.trans p2).cons_inv⟩))
    · exact .inr (.inr (.inr (⟨rfl,(p.trans p3).cons_inv⟩)))
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩)
    · exact (h.cons _).trans p0.symm
    · exact (h.cons _).trans p1.symm
    · exact (h.cons _).trans p2.symm
    · exact (h.cons _).trans p3.symm
theorem four_routes (s a b c d : Nat) (mass_eq : a+b+c+d=2*n+s)
    (ha : farT n s a) (hb : farT n s b) (hc : farT n s c) (hd : farT n s d)
    (x y z w : Fin n) :
    (∀ v, 2 ≤ visits [(x,a),(y,b),(z,c),(w,d)] v) ↔
    ringT s x a y b z c w d ∨ ringT s x a y b w d z c ∨
    ringT s x a z c y b w d ∨ ringT s x a z c w d y b ∨
    ringT s x a w d y b z c ∨ ringT s x a w d z c y b ∨
    twinT s x a y b z c w d ∨ twinT s x a z c y b w d ∨ twinT s x a w d y b z c := by
  have ms : span [(x,a),(y,b),(z,c),(w,d)] = 2*n+s := by simp [span]; omega
  have hs : s<n := by unfold farT at ha; omega
  rw [slack_matching _ _ ms hs]
  have h (i j k l : Nat) :
      (ends [(x,i),(y,j),(z,k),(w,l)]).Perm (ends [(x,a),(y,b),(z,c),(w,d)]) ↔
      [jumpT x a,jumpT y b,jumpT z c,jumpT w d].Perm
        [jumpT x i,jumpT y j,jumpT z k,jumpT w l] := by
    exact ⟨fun p => p.symm,fun p => p.symm⟩
  constructor
  · rintro ⟨g,m,p,u⟩
    match g with
    | [(x',i),(y',j),(z',k),(w',l)] =>
      simp at m
      obtain ⟨ex,ey,ez,ew⟩ := m
      subst x' y' z' w'
      simp only [span,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at u
      rw [h] at p
      simp only [perms4,perms3,perms2] at p
      rcases p with ⟨e0,⟨e1,(⟨e2,e3⟩|⟨e2,e3⟩)⟩|⟨e1,(⟨e2,e3⟩|⟨e2,e3⟩)⟩|⟨e1,(⟨e2,e3⟩|⟨e2,e3⟩)⟩⟩|⟨e0,⟨e1,(⟨e2,e3⟩|⟨e2,e3⟩)⟩|⟨e1,(⟨e2,e3⟩|⟨e2,e3⟩)⟩|⟨e1,(⟨e2,e3⟩|⟨e2,e3⟩)⟩⟩|⟨e0,⟨e1,(⟨e2,e3⟩|⟨e2,e3⟩)⟩|⟨e1,(⟨e2,e3⟩|⟨e2,e3⟩)⟩|⟨e1,(⟨e2,e3⟩|⟨e2,e3⟩)⟩⟩|⟨e0,⟨e1,(⟨e2,e3⟩|⟨e2,e3⟩)⟩|⟨e1,(⟨e2,e3⟩|⟨e2,e3⟩)⟩|⟨e1,(⟨e2,e3⟩|⟨e2,e3⟩)⟩⟩
      · exact False.elim (no_fixedT s a ha x ⟨i,by omega,e0⟩)
      · exact False.elim (no_fixedT s a ha x ⟨i,by omega,e0⟩)
      · exact False.elim (no_fixedT s a ha x ⟨i,by omega,e0⟩)
      · exact False.elim (no_fixedT s a ha x ⟨i,by omega,e0⟩)
      · exact False.elim (no_fixedT s a ha x ⟨i,by omega,e0⟩)
      · exact False.elim (no_fixedT s a ha x ⟨i,by omega,e0⟩)
      · exact False.elim (no_fixedT s c hc z ⟨k,by omega,e2⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,j,k,l,by omega,e0,e1,e2,e3⟩))))))
      · exact False.elim (no_fixedT s d hd w ⟨l,by omega,e3⟩)
      · exact Or.inl ⟨i,j,k,l,by omega,e0,e1,e2,e3⟩
      · exact Or.inr (Or.inl ⟨i,j,l,k,by omega,e0,e1,e3,e2⟩)
      · exact False.elim (no_fixedT s c hc z ⟨k,by omega,e2⟩)
      · exact False.elim (no_fixedT s d hd w ⟨l,by omega,e3⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i,k,l,j,by omega,e0,e2,e3,e1⟩)))
      · exact False.elim (no_fixedT s b hb y ⟨j,by omega,e1⟩)
      · exact False.elim (no_fixedT s b hb y ⟨j,by omega,e1⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,k,j,l,by omega,e0,e2,e1,e3⟩)))))))
      · exact Or.inr (Or.inr (Or.inl ⟨i,k,j,l,by omega,e0,e2,e1,e3⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,l,k,j,by omega,e0,e3,e2,e1⟩)))))
      · exact False.elim (no_fixedT s c hc z ⟨k,by omega,e2⟩)
      · exact False.elim (no_fixedT s b hb y ⟨j,by omega,e1⟩)
      · exact False.elim (no_fixedT s b hb y ⟨j,by omega,e1⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,l,j,k,by omega,e0,e3,e1,e2⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨i,l,j,k,by omega,e0,e3,e1,e2⟩))))))))
    | [] => simp at m
    | [_] => simp at m
    | [_,_] => simp at m
    | [_,_,_] => simp at m
    | _::_::_::_::_::_ => simp at m
  · intro h0
    rcases h0 with ⟨i,j,k,l,u,e0,e1,e2,e3⟩|⟨i,j,l,k,u,e0,e1,e3,e2⟩|⟨i,k,j,l,u,e0,e2,e1,e3⟩|⟨i,k,l,j,u,e0,e2,e3,e1⟩|⟨i,l,j,k,u,e0,e3,e1,e2⟩|⟨i,l,k,j,u,e0,e3,e2,e1⟩|⟨i,j,k,l,u,e0,e1,e2,e3⟩|⟨i,k,j,l,u,e0,e2,e1,e3⟩|⟨i,l,j,k,u,e0,e3,e1,e2⟩
    · refine ⟨[(x,i),(y,j),(z,k),(w,l)],rfl,(h _ _ _ _).mpr ?_,by simp [span]; omega⟩
      simp only [perms4,perms3,perms2]
      exact Or.inr (Or.inl ⟨e0,Or.inr (Or.inl ⟨e1,Or.inr (⟨e2,e3⟩)⟩)⟩)
    · refine ⟨[(x,i),(y,j),(z,k),(w,l)],rfl,(h _ _ _ _).mpr ?_,by simp [span]; omega⟩
      simp only [perms4,perms3,perms2]
      exact Or.inr (Or.inl ⟨e0,Or.inr (Or.inr (⟨e1,Or.inl ⟨e2,e3⟩⟩))⟩)
    · refine ⟨[(x,i),(y,j),(z,k),(w,l)],rfl,(h _ _ _ _).mpr ?_,by simp [span]; omega⟩
      simp only [perms4,perms3,perms2]
      exact Or.inr (Or.inr (Or.inl ⟨e0,Or.inr (Or.inr (⟨e1,Or.inr (⟨e2,e3⟩)⟩))⟩))
    · refine ⟨[(x,i),(y,j),(z,k),(w,l)],rfl,(h _ _ _ _).mpr ?_,by simp [span]; omega⟩
      simp only [perms4,perms3,perms2]
      exact Or.inr (Or.inr (Or.inl ⟨e0,Or.inl ⟨e1,Or.inr (⟨e2,e3⟩)⟩⟩))
    · refine ⟨[(x,i),(y,j),(z,k),(w,l)],rfl,(h _ _ _ _).mpr ?_,by simp [span]; omega⟩
      simp only [perms4,perms3,perms2]
      exact Or.inr (Or.inr (Or.inr (⟨e0,Or.inr (Or.inr (⟨e1,Or.inl ⟨e2,e3⟩⟩))⟩)))
    · refine ⟨[(x,i),(y,j),(z,k),(w,l)],rfl,(h _ _ _ _).mpr ?_,by simp [span]; omega⟩
      simp only [perms4,perms3,perms2]
      exact Or.inr (Or.inr (Or.inr (⟨e0,Or.inl ⟨e1,Or.inl ⟨e2,e3⟩⟩⟩)))
    · refine ⟨[(x,i),(y,j),(z,k),(w,l)],rfl,(h _ _ _ _).mpr ?_,by simp [span]; omega⟩
      simp only [perms4,perms3,perms2]
      exact Or.inr (Or.inl ⟨e0,Or.inl ⟨e1,Or.inr (⟨e2,e3⟩)⟩⟩)
    · refine ⟨[(x,i),(y,j),(z,k),(w,l)],rfl,(h _ _ _ _).mpr ?_,by simp [span]; omega⟩
      simp only [perms4,perms3,perms2]
      exact Or.inr (Or.inr (Or.inl ⟨e0,Or.inr (Or.inr (⟨e1,Or.inl ⟨e2,e3⟩⟩))⟩))
    · refine ⟨[(x,i),(y,j),(z,k),(w,l)],rfl,(h _ _ _ _).mpr ?_,by simp [span]; omega⟩
      simp only [perms4,perms3,perms2]
      exact Or.inr (Or.inr (Or.inr (⟨e0,Or.inr (Or.inr (⟨e1,Or.inr (⟨e2,e3⟩)⟩))⟩)))
noncomputable def chiT (p : Prop) : Int := by
  classical
  exact if p then 1 else 0
theorem chi_pos {p : Prop} (h : p) : chiT p=1 := by simp [chiT,h]
theorem chi_neg {p : Prop} (h : ¬p) : chiT p=0 := by simp [chiT,h]
theorem chi_disjoint (p q : Prop) (h : p → q → False) : chiT (p ∨ q) = chiT p + chiT q := by
  by_cases u : p
  · simp [chiT,u,show ¬q from h u]
  · by_cases v : q <;> simp [chiT,u,v]
theorem chi_class (p q : Prop) : chiT (p ∨ q) = chiT q + (chiT p - chiT (p ∧ q)) := by
  by_cases u : q <;> by_cases v : p <;> simp [chiT,u,v]
theorem chi_union (p q r : Prop) :
    chiT ((p ∨ q) ∧ r) = chiT (p ∧ r) + chiT (q ∧ r) - chiT (p ∧ q ∧ r) := by
  by_cases u : p <;> by_cases v : q <;> by_cases w : r <;> simp [chiT,u,v,w]
theorem chi_diff (p q r : Prop) (h : p → q → False) :
    chiT (p ∨ q) - chiT ((p ∨ q) ∧ r) =
      (chiT p - chiT (p ∧ r)) + (chiT q - chiT (q ∧ r)) := by
  rw [chi_disjoint _ _ h,chi_union,chi_neg (p:=p ∧ q ∧ r) (fun e => h e.1 e.2.1)]
  omega
def rareT (n s a : Nat) := ¬(n≤a ∧ a≤n+s)
theorem no_twin (s a b c d : Nat) (mass_eq : a+b+c+d=2*n+s)
    (ha : farT n s a) (hb : farT n s b) (hc : farT n s c) (hd : farT n s d)
    (h : rareT n s (a+b)) (x y z w : Fin n) : ¬twinT s x a y b z c w d := by
  intro p
  obtain ⟨p1,p2,p3,p4⟩ := twin_arcs _ _ _ _ _ _ _ _ _ p
  exact h (splitT _ _ _ _ _ mass_eq ha hb hc hd _ _ _ _ p1 p2 p3 p4)
theorem twin_swap (s a b c d : Nat) (x y z w : Fin n) :
    twinT s x a y b z c w d ↔ twinT s x a y b w d z c := by
  constructor <;> rintro ⟨i,j,k,l,p,h1,h2,h3,h4⟩ <;> exact ⟨i,j,l,k,by omega,h1,h2,h4,h3⟩
theorem twin_swap12 (s a b c d : Nat) (x y z w : Fin n) :
    twinT s x a y b z c w d ↔ twinT s y b x a z c w d := by
  constructor <;> rintro ⟨i,j,k,l,p,h1,h2,h3,h4⟩ <;> exact ⟨j,i,k,l,by omega,h2,h1,h3,h4⟩
theorem ring_turn (s a b c d : Nat) (x y z w : Fin n) :
    ringT s x a y b z c w d ↔ ringT s w d x a y b z c := by
  constructor
  · rintro ⟨i,j,k,l,p,h1,h2,h3,h4⟩
    exact ⟨l,i,j,k,by omega,h4,h1,h2,h3⟩
  · rintro ⟨i,j,k,l,p,h1,h2,h3,h4⟩
    exact ⟨j,k,l,i,by omega,h2,h3,h4,h1⟩
set_option maxHeartbeats 1500000 in
theorem chi_four (s a b c d : Nat) (mass_eq : a+b+c+d=2*n+s)
    (ha : farT n s a) (hb : farT n s b) (hc : farT n s c) (hd : farT n s d)
    (ac : rareT n s (a+c)) (ad : rareT n s (a+d)) (x y z w : Fin n) :
    chiT (∀ v, 2 ≤ visits [(x,a),(y,b),(z,c),(w,d)] v) =
      chiT (twinT s x a y b z c w d) +
      ((chiT (ringT s x a y b z c w d) - chiT (ringT s x a y b z c w d ∧ twinT s x a y b z c w d)) +
       ((chiT (ringT s x a y b w d z c) - chiT (ringT s x a y b w d z c ∧ twinT s x a y b z c w d)) +
       ((chiT (ringT s x a z c y b w d) - chiT (ringT s x a z c y b w d ∧ twinT s x a y b z c w d)) +
       ((chiT (ringT s x a z c w d y b) - chiT (ringT s x a z c w d y b ∧ twinT s x a y b z c w d)) +
       ((chiT (ringT s x a w d y b z c) - chiT (ringT s x a w d y b z c ∧ twinT s x a y b z c w d)) +
       ((chiT (ringT s x a w d z c y b) - chiT (ringT s x a w d z c y b ∧ twinT s x a y b z c w d)))))))) := by
  have u := no_twin s a c b d (by omega) ha hc hb hd ac x z y w
  have v := no_twin s a d b c (by omega) ha hd hb hc ad x w y z
  have h := four_routes _ _ _ _ _ mass_eq ha hb hc hd x y z w
  simp only [u,v,or_false] at h
  have e : (∀ v, 2 ≤ visits [(x,a),(y,b),(z,c),(w,d)] v) ↔
      (ringT s x a y b z c w d ∨
        ringT s x a y b w d z c ∨
        ringT s x a z c y b w d ∨
        ringT s x a z c w d y b ∨
        ringT s x a w d y b z c ∨
        ringT s x a w d z c y b) ∨ twinT s x a y b z c w d := by
    simpa only [or_assoc] using h
  rw [propext e,chi_class]
  have h0 : ringT s x a y b z c w d → (ringT s x a y b w d z c ∨ ringT s x a z c y b w d ∨ ringT s x a z c w d y b ∨ ringT s x a w d y b z c ∨ ringT s x a w d z c y b) → False := by
    intro p q
    obtain ⟨p0,p1,p2,p3⟩ := ring_arcs _ _ _ _ _ _ _ _ _ p
    rcases q with q|q|q|q|q
    · obtain ⟨q0,q1,q2,q3⟩ := ring_arcs _ _ _ _ _ _ _ _ _ q
      exact separateT _ _ _ hc _ _ _ p1 q1 p2
    · obtain ⟨q0,q1,q2,q3⟩ := ring_arcs _ _ _ _ _ _ _ _ _ q
      exact separateT _ _ _ hb _ _ _ p0 q0 p1
    · obtain ⟨q0,q1,q2,q3⟩ := ring_arcs _ _ _ _ _ _ _ _ _ q
      exact separateT _ _ _ hb _ _ _ p0 q0 p1
    · obtain ⟨q0,q1,q2,q3⟩ := ring_arcs _ _ _ _ _ _ _ _ _ q
      exact separateT _ _ _ hd _ _ _ q0 p0 q1
    · have z0 := reverse_splits s a b c d (by omega) ha hb hc hd _ _ _ _ p q
      exact ad z0.2
  have h1 : ringT s x a y b w d z c → (ringT s x a z c y b w d ∨ ringT s x a z c w d y b ∨ ringT s x a w d y b z c ∨ ringT s x a w d z c y b) → False := by
    intro p q
    obtain ⟨p0,p1,p2,p3⟩ := ring_arcs _ _ _ _ _ _ _ _ _ p
    rcases q with q|q|q|q
    · obtain ⟨q0,q1,q2,q3⟩ := ring_arcs _ _ _ _ _ _ _ _ _ q
      exact separateT _ _ _ hc _ _ _ q0 p0 q1
    · have z0 := reverse_splits s a b d c (by omega) ha hb hd hc _ _ _ _ p q
      exact ac z0.2
    · obtain ⟨q0,q1,q2,q3⟩ := ring_arcs _ _ _ _ _ _ _ _ _ q
      exact separateT _ _ _ hb _ _ _ p0 q0 p1
    · obtain ⟨q0,q1,q2,q3⟩ := ring_arcs _ _ _ _ _ _ _ _ _ q
      exact separateT _ _ _ hb _ _ _ p0 q0 p1
  have h2 : ringT s x a z c y b w d → (ringT s x a z c w d y b ∨ ringT s x a w d y b z c ∨ ringT s x a w d z c y b) → False := by
    intro p q
    obtain ⟨p0,p1,p2,p3⟩ := ring_arcs _ _ _ _ _ _ _ _ _ p
    rcases q with q|q|q
    · obtain ⟨q0,q1,q2,q3⟩ := ring_arcs _ _ _ _ _ _ _ _ _ q
      exact separateT _ _ _ hd _ _ _ p2 q3 p3
    · have z0 := reverse_splits s a c b d (by omega) ha hc hb hd _ _ _ _ p q
      exact ac z0.1
    · obtain ⟨q0,q1,q2,q3⟩ := ring_arcs _ _ _ _ _ _ _ _ _ q
      exact separateT _ _ _ hd _ _ _ q0 p0 q1
  have h3 : ringT s x a z c w d y b → (ringT s x a w d y b z c ∨ ringT s x a w d z c y b) → False := by
    intro p q
    obtain ⟨p0,p1,p2,p3⟩ := ring_arcs _ _ _ _ _ _ _ _ _ p
    rcases q with q|q
    · obtain ⟨q0,q1,q2,q3⟩ := ring_arcs _ _ _ _ _ _ _ _ _ q
      exact separateT _ _ _ hc _ _ _ p0 q0 p1
    · obtain ⟨q0,q1,q2,q3⟩ := ring_arcs _ _ _ _ _ _ _ _ _ q
      exact separateT _ _ _ hc _ _ _ p0 q0 p1
  have h4 : ringT s x a w d y b z c → (ringT s x a w d z c y b) → False := by
    intro p q
    obtain ⟨p0,p1,p2,p3⟩ := ring_arcs _ _ _ _ _ _ _ _ _ p
    · obtain ⟨q0,q1,q2,q3⟩ := ring_arcs _ _ _ _ _ _ _ _ _ q
      exact separateT _ _ _ hc _ _ _ p2 q3 p3
  rw [chi_diff _ _ _ h0,chi_diff _ _ _ h1,chi_diff _ _ _ h2,chi_diff _ _ _ h3,chi_diff _ _ _ h4]
def routeT (s a b c d j l k : Nat) (x y z w : Fin n) :=
  jumpT x a=jumpT y j ∧ jumpT y b=jumpT z k ∧ jumpT z c=jumpT w l ∧
    jumpT w d=jumpT x (s-j-l-k)
theorem step_backT (a b i j : Nat) (x y : Fin n) (mass_eq : a+b=n+(i+j))
    (e : jumpT x a=jumpT y j) : jumpT y b=jumpT x i := by
  have p : jumpT (jumpT y b) j = jumpT (jumpT x i) j := by
    rw [jump_comm,← e,jump_add,mass_eq,jump_add]
    exact congrArg (fun v => x+v) (Fin.ext (Nat.add_mod_left _ _))
  exact ((move _ _ _).mp p).trans (cancel _ _)
theorem route_finish (s a b c d j l k : Nat) (x y z w : Fin n)
    (m : a+b+c+d=2*n+s) (h : j+l+k≤s) :
    routeT s a b c d j l k x y z w ↔
    jumpT x a=jumpT y j ∧ jumpT y b=jumpT z k ∧ jumpT z c=jumpT w l := by
  refine ⟨fun p => ⟨p.1,p.2.1,p.2.2.1⟩,?_⟩
  rintro ⟨e,f,g⟩
  refine ⟨e,f,g,?_⟩
  have p : jumpT (jumpT w d) (l+(k+j)) = jumpT (jumpT x (s-j-l-k)) (l+(k+j)) := by
    rw [jump_comm,← jump_add w,← g,jump_comm z c,← jump_add z k j]
    rw [← f,jump_comm y b,← e,jump_add,jump_add,jump_add,← Nat.add_assoc,← Nat.add_assoc,m,jump_add,
      show s-j-l-k+(l+(k+j))=s by omega]
    have u : Fin.ofNat n (2*n+s) = Fin.ofNat n s := by
      apply Fin.ext
      change (2*n+s)%n=s%n
      rw [Nat.add_comm,Nat.add_mul_mod_self_right]
    rw [jumpT,u]
  exact ((move _ _ _).mp p).trans (cancel _ _)
theorem meet_route (s a b c d j l k : Nat) (x y z w : Fin n)
    (m : a+b+c+d=2*n+s) (ha : farT n s a) (hb : farT n s b)
    (hc : farT n s c) (hd : farT n s d)
    (h : j+l+k≤s) (p : routeT s a b c d j l k x y z w) :
    twinT s x a y b z c w d ↔ n+j≤a+b ∧ n+l≤c+d := by
  constructor
  · rintro ⟨i',j',k',l',m',q,r,v,t⟩
    have hn : s<n := by unfold farT at ha; omega
    have e := jump_cancel _ _ _ (by omega) (by omega) (p.1.symm.trans q)
    have f := jump_cancel _ _ _ (by omega) (by omega) (p.2.2.1.symm.trans v)
    have := loopT _ _ _ ha hb x y i' j' (by omega) (by omega) q r
    have := loopT _ _ _ hc hd z w k' l' (by omega) (by omega) v t
    omega
  · rintro ⟨u,v⟩
    exact ⟨a+b-n-j,j,c+d-n-l,l,by omega,p.1,step_backT _ _ _ _ _ _ (by omega) p.1,
      p.2.2.1,step_backT _ _ _ _ _ _ (by omega) p.2.2.1⟩
theorem sig_swapT {k : Nat} (s : Nat) (F : Fin k → Nat → Int) :
    S (fun x => sig s (F x)) = sig s (fun j => S (fun x => F x j)) := by
  induction s with
  | zero => simp [sig_zero,scon]
  | succ s ih => simp only [sig_succ,sadd,ih]
theorem chi_sig (s : Nat) (P : Nat → Prop)
    (h : ∀ i j, i<s → j<s → P i → P j → i=j) :
    chiT (∃ i, i<s ∧ P i) = sig s (fun i => chiT (P i)) := by
  by_cases e : ∃ i, i<s ∧ P i
  · rw [chi_pos e]
    obtain ⟨i,hi,p⟩ := e
    refine Eq.trans (sig_unit s i hi).symm (sig_congr _ _ _ ?_)
    intro j hj
    by_cases q : j=i
    · subst j
      rw [ite_eq_left rfl,chi_pos p]
    · rw [ite_eq_right q,chi_neg (fun r => q (h j i hj hi r p))]
  · rw [chi_neg e]
    have q : sig s (fun i => chiT (P i)) = sig s (fun _ => 0) :=
      sig_congr _ _ _ (fun i hi => chi_neg (fun r => e ⟨i,hi,r⟩))
    rw [q,sig_const,Int.mul_zero]
theorem chi_pickT (x : Fin n) (a b : Nat) (P : Fin n → Prop) :
    S (fun y => chiT (jumpT x a=jumpT y b ∧ P y)) =
      chiT (P (jumpT x a+inv (Fin.ofNat n b))) := by
  let v := jumpT x a+inv (Fin.ofNat n b)
  have h (y) : jumpT x a=jumpT y b ↔ y=v := by rw [eq_comm]; exact move _ _ _
  have e (y) : chiT (jumpT x a=jumpT y b ∧ P y) = hit y v*chiT (P y) := by
    by_cases g : y=v
    · rw [propext (h y),hit,ite_eq_left g,Int.one_mul,propext (and_iff_right g)]
    · rw [chi_neg (fun q => g ((h y).mp q.1)),hit,ite_eq_right g,Int.zero_mul]
  simp only [e]
  exact pick v (fun y => chiT (P y))
theorem chi_endT (x : Fin n) (a b : Nat) (p : Prop) :
    S (fun y => chiT (jumpT x a=jumpT y b ∧ p)) = chiT p :=
  chi_pickT x a b (fun _ => p)
theorem chain_fixed (s a b c d j l k : Nat) (x : Fin n) (m : a+b+c+d=2*n+s)
    (h : j+l+k≤s) (p : Prop) :
    S (fun y => S (fun z => S (fun w =>
      chiT (routeT s a b c d j l k x y z w ∧ p)))) = chiT p := by
  have eq (y z w) : routeT s a b c d j l k x y z w ∧ p ↔
      jumpT z c=jumpT w l ∧ (jumpT y b=jumpT z k ∧ (jumpT x a=jumpT y j ∧ p)) := by
    rw [route_finish _ _ _ _ _ _ _ _ _ _ _ _ m h]
    grind
  simp only [eq,chi_endT]
theorem route_expand (s a b c d : Nat) (x y z w : Fin n) (hs : s<n) (p : Prop) :
    chiT (ringT s x a y b z c w d ∧ p) =
      sig (s+1) (fun j => sig (s-j+1) (fun l => sig (s-j-l+1) (fun k =>
        chiT (routeT s a b c d j l k x y z w ∧ p)))) := by
  have e : ringT s x a y b z c w d ∧ p ↔
      ∃ j, j<s+1 ∧ ∃ l, l<s-j+1 ∧ ∃ k, k<s-j-l+1 ∧ routeT s a b c d j l k x y z w ∧ p := by
    constructor
    · rintro ⟨⟨i,j,k,l,m,e,f,g,t⟩,u⟩
      exact ⟨j,by omega,l,by omega,k,by omega,⟨e,f,g,by rwa [show s-j-l-k=i by omega]⟩,u⟩
    · rintro ⟨j,hj,l,hl,k,hk,⟨e,f,g,t⟩,u⟩
      exact ⟨⟨s-j-l-k,j,k,l,by omega,e,f,g,t⟩,u⟩
  rw [propext e,chi_sig]
  · apply sig_congr
    intro j hj
    rw [chi_sig]
    · apply sig_congr
      intro l hl
      rw [chi_sig]
      rintro u v hu hv ⟨r,_⟩ ⟨r',_⟩
      exact jump_cancel _ _ _ (by omega) (by omega) (r.2.1.symm.trans r'.2.1)
    · rintro u v hu hv ⟨_,_,r,_⟩ ⟨_,_,r',_⟩
      exact jump_cancel _ _ _ (by omega) (by omega) (r.2.2.1.symm.trans r'.2.2.1)
  · rintro u v hu hv ⟨_,_,_,_,r,_⟩ ⟨_,_,_,_,r',_⟩
    exact jump_cancel _ _ _ (by omega) (by omega) (r.1.symm.trans r'.1)
theorem ring_integral (s a b c d : Nat) (x : Fin n) (m : a+b+c+d=2*n+s) (hs : s<n)
    (P : Fin n → Fin n → Fin n → Prop) (F : Nat → Nat → Prop)
    (q : ∀ y z w j l k, j+l+k≤s → routeT s a b c d j l k x y z w → (P y z w ↔ F j l)) :
    S (fun y => S (fun z => S (fun w =>
      chiT (ringT s x a y b z c w d ∧ P y z w)))) =
    sig (s+1) (fun j => sig (s-j+1) (fun l => ((s-j-l+1:Nat):Int)*chiT (F j l))) := by
  simp only [route_expand _ _ _ _ _ _ _ _ _ hs,sig_swapT]
  apply sig_congr
  intro j hj
  apply sig_congr
  intro l hl
  rw [← sig_const]
  apply sig_congr
  intro k hk
  have a0 : j+l+k≤s := by omega
  have h (y z w) : (routeT s a b c d j l k x y z w ∧ P y z w) ↔
      routeT s a b c d j l k x y z w ∧ F j l := by
    constructor <;> rintro ⟨r,g⟩
    · exact ⟨r,(q _ _ _ _ _ _ a0 r).mp g⟩
    · exact ⟨r,(q _ _ _ _ _ _ a0 r).mpr g⟩
  simp only [h]
  exact chain_fixed _ _ _ _ _ _ _ _ x m a0 _
theorem twin_integral (s a b c d r t : Nat) (x : Fin n)
    (ha : farT n s a) (hb : farT n s b) (hc : farT n s c) (hd : farT n s d)
    (m : r+t=s) (hr : a+b=n+r) (ht : c+d=n+t) :
    S (fun y => S (fun z => S (fun w => chiT (twinT s x a y b z c w d)))) =
    ((r+1:Nat):Int)*(n*((t+1:Nat):Int)) := by
  have hn : s<n := by unfold farT at ha; omega
  have q (y z w) : twinT s x a y b z c w d ↔
      ∃ j, j<r+1 ∧ ∃ l, l<t+1 ∧ jumpT x a=jumpT y j ∧ jumpT z c=jumpT w l := by
    constructor
    · rintro ⟨i,j,k,l,u,e,f,g,h⟩
      have := loopT _ _ _ ha hb x y i j (by omega) (by omega) e f
      have := loopT _ _ _ hc hd z w k l (by omega) (by omega) g h
      exact ⟨j,by omega,l,by omega,e,g⟩
    · rintro ⟨j,hj,l,hl,e,f⟩
      exact ⟨r-j,j,t-l,l,by omega,e,step_backT _ _ _ _ _ _ (by omega) e,
        f,step_backT _ _ _ _ _ _ (by omega) f⟩
  have u (y z w) : chiT (twinT s x a y b z c w d) =
      sig (r+1) (fun j => sig (t+1) (fun l =>
        chiT (jumpT z c=jumpT w l ∧ jumpT x a=jumpT y j))) := by
    rw [propext (q y z w),chi_sig]
    · apply sig_congr
      intro j hj
      rw [chi_sig]
      · simp only [and_comm (a:=jumpT x a=jumpT y j)]
      · rintro i l hi hl ⟨_,e⟩ ⟨_,f⟩
        exact jump_cancel _ _ _ (by omega) (by omega) (e.symm.trans f)
    · rintro i j hi hj ⟨_,_,e,_⟩ ⟨_,_,f,_⟩
      exact jump_cancel _ _ _ (by omega) (by omega) (e.symm.trans f)
  have a1 (j) : S (fun y => chiT (jumpT x a=jumpT y j)) = 1 := by
    have e := chi_endT x a j True
    simpa only [and_true,chi_pos True.intro] using e
  simp only [u,sig_swapT,chi_endT,scon,smul,a1,Int.mul_one,sig_const]
omit [NeZero n] in
theorem sig_triangle (s : Nat) :
    2*sig (s+1) (fun l => ((s-l+1:Nat):Int)) = ((s:Int)+1)*(s+2) := by
  induction s with
  | zero => decide
  | succ s ih =>
    have h (l) (hl : l<s+1) : ((s+1-l+1:Nat):Int)= ((s-l+1:Nat):Int)+1 := by omega
    rw [sig_succ,sig_congr _ _ _ h,sig_plus,sig_const]
    simp only [Nat.sub_self,Int.natCast_add,Int.natCast_one]
    grind
omit [NeZero n] in
theorem sig_stars (s : Nat) :
    6*sig (s+1) (fun j => sig (s-j+1) (fun l => ((s-j-l+1:Nat):Int))) =
      ((s:Int)+1)*(s+2)*(s+3) := by
  let f (j) := sig (j+1) (fun l => ((j-l+1:Nat):Int))
  change 6*sig (s+1) (fun j => f (s-j))=_
  induction s with
  | zero => decide
  | succ s ih =>
    have h : sig (s+1+1) (fun j => f (s+1-j)) = f (s+1)+sig (s+1) (fun j => f (s-j)) := by
      unfold sig
      rw [List.range_succ_eq_map,tc]
      simp [tot,Function.comp_def]
    rw [h]
    have e : 2*f (s+1) = (((s+1:Nat):Int)+1)*(((s+1:Nat):Int)+2) := sig_triangle _
    grind
omit [NeZero n] in
theorem sig_trim (k t : Nat) (h : t≤k) (F : Nat → Int) :
    sig k (fun i => F i * chiT (i<t)) = sig t F := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  induction l with
  | zero =>
    apply sig_congr
    intro i hi
    rw [chi_pos (show i<t from hi),Int.mul_one]
  | succ l ih =>
    rw [← Nat.add_assoc,sig_succ,chi_neg (by omega),Int.mul_zero,Int.add_zero,ih (by omega)]
omit [NeZero n] in
theorem sig_rectangle (r t : Nat) :
    2*sig (r+1) (fun j => sig (t+1) (fun l => ((r+t-j-l+1:Nat):Int))) =
      ((r:Int)+1)*(t+1)*(r+t+2) := by
  have q (j) (hj : j<r+1) :
      sig (t+1) (fun l => ((r+t-j-l+1:Nat):Int)) =
      ((r-j+1:Nat):Int)*((t:Int)+1) + sig (t+1) (fun l => ((t-l+1:Nat):Int)) - ((t:Int)+1) := by
    have a (l) (hl : l<t+1) : ((r+t-j-l+1:Nat):Int) = ((r-j:Nat):Int)+((t-l+1:Nat):Int) := by omega
    rw [sig_congr _ _ _ a,sig_plus,sig_const]
    grind
  have h (j) (hj : j<r+1) :
      sig (t+1) (fun l => ((r+t-j-l+1:Nat):Int)) =
      ((t:Int)+1)*((r-j+1:Nat):Int)+(sig (t+1) (fun l => ((t-l+1:Nat):Int)) - ((t:Int)+1)) := by
    rw [q j hj]
    grind
  rw [sig_congr _ _ _ h,sig_plus,sig_const,sig_times]
  have := sig_triangle r
  have := sig_triangle t
  grind
omit [NeZero n] in
theorem sig_intersection (n r t s a b c d : Nat) (m : r+t=s)
    (hr : a+b=n+r) (ht : c+d=n+t) :
    2*sig (s+1) (fun j => sig (s-j+1) (fun l =>
      ((s-j-l+1:Nat):Int)*chiT (n+j≤a+b ∧ n+l≤c+d))) =
    ((r:Int)+1)*(t+1)*(s+2) := by
  subst s
  let F (j : Nat) := sig (t+1) (fun l => ((r+t-j-l+1:Nat):Int))
  have q (j) (_hj : j<r+t+1) :
      sig (r+t-j+1) (fun l => ((r+t-j-l+1:Nat):Int)*chiT (n+j≤a+b ∧ n+l≤c+d)) =
      F j * chiT (j<r+1) := by
    by_cases u : j<r+1
    · rw [chi_pos u,Int.mul_one]
      have e (l) : n+j≤a+b ∧ n+l≤c+d ↔ l<t+1 := by omega
      simp only [e]
      exact sig_trim _ _ (by omega) _
    · have e (l) : ¬(n+j≤a+b ∧ n+l≤c+d) := by omega
      simp only [chi_neg u,chi_neg (e _),Int.mul_zero,sig_const]
  rw [sig_congr _ _ _ q,sig_trim _ _ (by omega)]
  simpa only [F,Int.natCast_add] using sig_rectangle r t
def quadT (F : Fin n → Fin n → Fin n → Fin n → Int) :=
  S (fun x => S (fun y => S (fun z => S (F x y z))))
omit [NeZero n] in
theorem quad12 (F : Fin n → Fin n → Fin n → Fin n → Int) :
    quadT F = quadT (fun y x z w => F x y z w) := sum_swap (fun x y => S (fun z => S (F x y z)))
omit [NeZero n] in
theorem quad23 (F : Fin n → Fin n → Fin n → Fin n → Int) :
    quadT F = quadT (fun x z y w => F x y z w) := by
  unfold quadT
  congr 1
  funext x
  exact sum_swap (fun y z => S (F x y z))
omit [NeZero n] in
theorem quad34 (F : Fin n → Fin n → Fin n → Fin n → Int) :
    quadT F = quadT (fun x y w z => F x y z w) := by
  unfold quadT
  congr 1
  funext x
  congr 1
  funext y
  exact sum_swap (F x y)
omit [NeZero n] in
theorem quad_plus (F G : Fin n → Fin n → Fin n → Fin n → Int) :
    quadT (fun x y z w => F x y z w + G x y z w) = quadT F + quadT G := by
  simp only [quadT,sadd]
omit [NeZero n] in
theorem quad_minus (F G : Fin n → Fin n → Fin n → Fin n → Int) :
    quadT (fun x y z w => F x y z w - G x y z w) = quadT F - quadT G := by
  simp only [quadT,ssub]
theorem quad_cover (a b c d : Nat) :
    quadT (n:=n) (fun x y z w => chiT (∀ v, 2 ≤ visits [(x,a),(y,b),(z,c),(w,d)] v)) =
    n*placements [b,c,d] (arc (0:Fin n) a) := by
  have e (x y z w : Fin n) :
      chiT (∀ v, 2 ≤ visits [(x,a),(y,b),(z,c),(w,d)] v) =
      covered (fun v => 0+arc x a v+arc y b v+arc z c v+arc w d v) := by
    simp only [covered_spec,visits,Int.add_zero,Int.zero_add,Int.add_assoc]
    split
    · exact chi_pos ‹_›
    · exact chi_neg ‹_›
  rw [← any_total]
  simp only [e,quadT,placements]
def baseT (s : Nat) := ((s:Int)+1)*(s+2)*(s+3)
def waysT (s : Nat) := sig (s+1) (fun j => sig (s-j+1) (fun l => ((s-j-l+1:Nat):Int)))
noncomputable def crossingT (n s a b c d : Nat) := sig (s+1) (fun j => sig (s-j+1) (fun l =>
  ((s-j-l+1:Nat):Int)*chiT (n+j≤a+b ∧ n+l≤c+d)))
theorem quad_ring (s a b c d : Nat) (m : a+b+c+d=2*n+s) (hs : s<n) :
    quadT (n:=n) (fun x y z w => chiT (ringT s x a y b z c w d)) = n*waysT s := by
  have q (x : Fin n) := ring_integral _ _ _ _ _ x m hs (fun _ _ _ => True)
    (fun _ _ => True) (by intros; exact Iff.rfl)
  simp only [and_true,chi_pos True.intro,Int.mul_one] at q
  simp only [quadT,q,scon,waysT]
theorem quad_inter (s a b c d : Nat) (m : a+b+c+d=2*n+s)
    (ha : farT n s a) (hb : farT n s b) (hc : farT n s c) (hd : farT n s d) :
    quadT (n:=n) (fun x y z w => chiT (ringT s x a y b z c w d ∧ twinT s x a y b z c w d)) =
      n*crossingT n s a b c d := by
  have hs : s<n := by unfold farT at ha; omega
  have q (x : Fin n) := ring_integral _ _ _ _ _ x m hs (fun y z w => twinT s x a y b z c w d)
    (fun j l => n+j≤a+b ∧ n+l≤c+d)
    (fun _ _ _ _ _ _ h p => meet_route _ _ _ _ _ _ _ _ _ _ _ _ m ha hb hc hd h p)
  simp only [quadT,q,scon,crossingT]
theorem alternatingT (s a b c d : Nat) (x y z w : Fin n) (hd : farT n s d) :
    chiT (ringT s x a z c y b w d ∧ twinT s x a y b z c w d) = 0 := by
  apply chi_neg
  rintro ⟨p,q⟩
  obtain ⟨_,_,u,v⟩ := ring_arcs _ _ _ _ _ _ _ _ _ p
  obtain ⟨_,h,_,_⟩ := twin_arcs _ _ _ _ _ _ _ _ _ q
  exact separateT _ _ _ hd _ _ _ u h v
theorem all_counts (s a b c d : Nat) (m : a+b+c+d=2*n+s)
    (ha : farT n s a) (hb : farT n s b) (hc : farT n s c) (hd : farT n s d)
    (ac : rareT n s (a+c)) (ad : rareT n s (a+d)) :
    n * placements [b,c,d] (arc (0:Fin n) a) =
      quadT (n:=n) (fun x y z w => chiT (twinT s x a y b z c w d)) +
      (n:Int)*(baseT s-4*crossingT n s a b c d) := by
  have u (x y z w : Fin n) := chi_four s a b c d m ha hb hc hd ac ad x y z w
  have hs : s<n := by unfold farT at ha; omega
  have v (x y z w : Fin n) : twinT s x a y b z c w d ↔ twinT s y b x a w d z c :=
    (twin_swap12 _ _ _ _ _ _ _ _ _).trans (twin_swap _ _ _ _ _ _ _ _ _)
  have f (x y z w : Fin n) :
      chiT (ringT s x a w d y b z c ∧ twinT s x a y b z c w d) = 0 := by
    rw [propext (twin_swap _ _ _ _ _ _ _ _ _)]
    exact alternatingT _ _ _ _ _ _ _ _ _ hc
  have r : (6:Int)*waysT s = baseT s := sig_stars s
  rw [← quad_cover]
  simp only [u,quad_plus,quad_minus,alternatingT s a b c d _ _ _ _ hd,f]
  have raw0 : quadT (n:=n) (fun x y z w => chiT (ringT s x a y b z c w d)) = n * waysT s := by
    exact quad_ring s a b c d (by omega) hs
  have cross0 : quadT (n:=n) (fun x y z w => chiT (ringT s x a y b z c w d ∧ twinT s x a y b z c w d)) =
      n * crossingT n s a b c d := by
    rw [quad_inter s a b c d (by omega) ha hb hc hd]
  have raw1 : quadT (n:=n) (fun x y z w => chiT (ringT s x a y b w d z c)) = n * waysT s := by
    rw [quad34]
    exact quad_ring s a b d c (by omega) hs
  have cross1 : quadT (n:=n) (fun x y z w => chiT (ringT s x a y b w d z c ∧ twinT s x a y b z c w d)) =
      n * crossingT n s a b c d := by
    simp only [twin_swap s a b c d]
    rw [quad34]
    rw [quad_inter s a b d c (by omega) ha hb hd hc]
    simp only [crossingT,Nat.add_comm d c]
  have raw2 : quadT (n:=n) (fun x y z w => chiT (ringT s x a z c y b w d)) = n * waysT s := by
    rw [quad23]
    exact quad_ring s a c b d (by omega) hs
  have raw3 : quadT (n:=n) (fun x y z w => chiT (ringT s x a z c w d y b)) = n * waysT s := by
    rw [quad23,quad34]
    exact quad_ring s a c d b (by omega) hs
  have cross3 : quadT (n:=n) (fun x y z w => chiT (ringT s x a z c w d y b ∧ twinT s x a y b z c w d)) =
      n * crossingT n s a b c d := by
    simp only [ring_turn s a c d b,twin_swap12 s a b c d]
    rw [quad12]
    rw [quad_inter s b a c d (by omega) hb ha hc hd]
    simp only [crossingT,Nat.add_comm b a]
  have raw4 : quadT (n:=n) (fun x y z w => chiT (ringT s x a w d y b z c)) = n * waysT s := by
    rw [quad34,quad23]
    exact quad_ring s a d b c (by omega) hs
  have raw5 : quadT (n:=n) (fun x y z w => chiT (ringT s x a w d z c y b)) = n * waysT s := by
    rw [quad34,quad23,quad34]
    exact quad_ring s a d c b (by omega) hs
  have cross5 : quadT (n:=n) (fun x y z w => chiT (ringT s x a w d z c y b ∧ twinT s x a y b z c w d)) =
      n * crossingT n s a b c d := by
    simp only [ring_turn s a d c b,v]
    rw [quad12,quad34]
    rw [quad_inter s b a d c (by omega) hb ha hd hc]
    simp only [crossingT,Nat.add_comm b a,Nat.add_comm d c]
  have empty : quadT (n:=n) (fun _ _ _ _ => 0) = 0 := by simp [quadT,scon]
  rw [raw0,cross0,raw1,cross1,raw2,raw3,cross3,raw4,raw5,cross5,empty,← r]
  grind
def pairValue (n s r t : Nat) := baseT s + ((r:Int)+1)*(t+1)*(n-4-2*(s:Int))
theorem one_pairT (s a b c d r t : Nat) (m : a+b+c+d=2*n+s)
    (ha : farT n s a) (hb : farT n s b) (hc : farT n s c) (hd : farT n s d)
    (ac : rareT n s (a+c)) (ad : rareT n s (a+d))
    (p : r+t=s) (hr : a+b=n+r) (ht : c+d=n+t) :
    placements [b,c,d] (arc (0:Fin n) a) = pairValue n s r t := by
  apply Int.eq_of_mul_eq_mul_left (a:=(n:Int)) (by exact_mod_cast NeZero.ne n)
  rw [all_counts _ _ _ _ _ m ha hb hc hd ac ad]
  have q (x : Fin n) := twin_integral _ _ _ _ _ _ _ x ha hb hc hd p hr ht
  simp only [quadT,q,scon,pairValue]
  have z : 2*crossingT n s a b c d = ((r:Int)+1)*(t+1)*(s+2) :=
    sig_intersection _ _ _ _ _ _ _ _ p hr ht
  grind
theorem no_pairT (s a b c d : Nat) (m : a+b+c+d=2*n+s)
    (ha : farT n s a) (hb : farT n s b) (hc : farT n s c) (hd : farT n s d)
    (ac : rareT n s (a+c)) (ad : rareT n s (a+d)) (ab : rareT n s (a+b)) :
    placements [b,c,d] (arc (0:Fin n) a) = baseT s := by
  apply Int.eq_of_mul_eq_mul_left (a:=(n:Int)) (by exact_mod_cast NeZero.ne n)
  rw [all_counts _ _ _ _ _ m ha hb hc hd ac ad]
  have q (x y z w : Fin n) := chi_neg (no_twin _ _ _ _ _ m ha hb hc hd ab x y z w)
  have e (i j : Nat) : ¬(n+i≤a+b ∧ n+j≤c+d) := by unfold rareT at ab; omega
  simp only [quadT,q,scon,crossingT,chi_neg (e _ _),Int.mul_zero,sig_const,
    Int.sub_zero,Int.zero_add]
theorem swap_bdT (a b c d : Nat) :
    placements [b,c,d] (arc (0:Fin n) a) = placements [d,c,b] (arc (0:Fin n) a) := by
  apply Int.eq_of_mul_eq_mul_left (a:=(n:Int)) (by exact_mod_cast NeZero.ne n)
  rw [← quad_cover,← quad_cover,quad23,quad34,quad23]
  congr 1
  funext x y z w
  have p : visits [(x,a),(w,b),(z,c),(y,d)] = visits [(x,a),(y,d),(z,c),(w,b)] := by
    funext i
    simp only [visits]
    omega
  rw [p]
def movedT (t s u : Nat) [NeZero (10*t)] :=
  placements [7*t+u-1,4*t,6*t+s+1-u] (arc (0:Fin (10*t)) (3*t))
theorem transfer_formula (t s j : Nat) [NeZero (10*t)] (hs : s<t) (hj : j≤s) :
    movedT t s (j+1) = pairValue (10*t) s j (s-j) := by
  unfold movedT
  apply one_pairT <;> first | omega | (unfold farT; omega) | (unfold rareT; omega)
theorem transfer_before (t s : Nat) [NeZero (10*t)] (hs : s+1<t) :
    movedT t s 0 = baseT s := by
  unfold movedT
  apply no_pairT <;> first | omega | (unfold farT; omega) | (unfold rareT; omega)
theorem transfer_edge (t s : Nat) [NeZero (10*t)] (hs : s+1=t) :
    movedT t s 0 = movedT t s 1 := by
  rw [transfer_formula t s 0 (by omega) (by omega)]
  unfold movedT
  rw [swap_bdT]
  apply one_pairT <;> first | omega | (unfold farT; omega) | (unfold rareT; omega)
theorem transfer_ratio (t s : Nat) [NeZero (10*t)] (hs : s+1<t) :
    0 < movedT t s 0 ∧ movedT t s 1 * ((s:Int)+2) * (s+3) =
    movedT t s 0 * (((s:Int)+2)*(s+3)+(10*t-4-2*(s:Int))) := by
  rw [transfer_before _ _ hs,transfer_formula _ _ 0 (by omega) (by omega)]
  constructor
  · unfold baseT
    exact Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
  · simp only [baseT,pairValue,Nat.sub_zero,Int.natCast_mul]
    grind
def rawAtT (t s u : Nat) : Nat → Int
  | 0 => 0
  | k+1 => placements [7*t+u-1,4*t,6*t+s+1-u] (arc (0:Fin (k+1)) (3*t))
def rawT (t s u : Nat) := rawAtT t s u (10*t)
theorem raw_eq (t s u : Nat) [NeZero (10*t)] : rawT t s u = movedT t s u := by
  have e (n : Nat) [NeZero n] : rawAtT t s u n =
      placements [7*t+u-1,4*t,6*t+s+1-u] (arc (0:Fin n) (3*t)) := by
    cases n with
    | zero => exact False.elim (NeZero.ne 0 rfl)
    | succ k => rfl
  exact e (10*t)
theorem raw_ratio (t s : Nat) (hs : s+1<t) :
    0<rawT t s 0 ∧ rawT t s 0<rawT t s 1 ∧
    rawT t s 0=((s:Int)+1)*((s+2)*(s+3)) ∧
    rawT t s 1-rawT t s 0=((s:Int)+1)*(10*t-4-2*(s:Int)) := by
  have ht : 0<10*t := by omega
  letI : NeZero (10*t) := ⟨by omega⟩
  simp only [raw_eq,transfer_before t s hs,transfer_formula t s 0 (by omega) (by omega),
    pairValue,baseT,Nat.sub_zero,Int.natCast_zero,Int.zero_add,Int.one_mul]
  have e : 0 < ((s:Int)+1)*(10*t-4-2*(s:Int)) :=
    Int.mul_pos (by omega) (by omega)
  have u : 0 < ((s:Int)+1)*(s+2)*(s+3) :=
    Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
  grind
theorem linear_smallT (C u n s : Nat) (sq : s*s<u*n)
    (bound : C*(2*C*u+1)<n) : C*(s+1)<n := by
  by_cases h : s≤2*C*u
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left C (Nat.add_le_add_right h 1)) bound
  · have a := Nat.mul_le_mul_left s (show 2*C*u≤s by omega)
    have b := Nat.mul_le_mul_left (C*u) (show s+1≤s*2 by omega)
    have p : C*(s+1)*u < n*u := by
      rw [Nat.mul_comm n u]
      apply Nat.lt_of_le_of_lt _ sq
      apply Nat.le_trans _ a
      rw [show C*(s+1)*u=C*u*(s+1) by grind,show s*(2*C*u)=C*u*(s*2) by grind]
      exact b
    exact Nat.lt_of_mul_lt_mul_right p
theorem upper_ratioT (t s p q : Nat) (hs : s+1<t) (e : q*(10*t)<p*(s*s)) :
    (q:Int)*rawT t s 1 < ((p:Int)+q)*rawT t s 0 := by
  obtain ⟨_,_,m,h⟩ := raw_ratio _ _ hs
  have a : (q:Int)*(10*t-4-2*(s:Int)) < (p:Int)*((s+2)*(s+3) : Int) := by
    have b : (q:Int)*(10*t:Int) < (p:Int)*(s*s:Int) := by exact_mod_cast e
    have c := Int.mul_le_mul_of_nonneg_left
      (show 10*(t:Int)-4-2*s≤10*t by omega) (Int.natCast_nonneg q)
    have d := Int.mul_le_mul_of_nonneg_left
      (show (s:Int)*s ≤ (s+2)*(s+3) by grind) (Int.natCast_nonneg p)
    omega
  have z := Int.mul_lt_mul_of_pos_left a (show 0<(s:Int)+1 by omega)
  have flip (u v : Int) : (s+1:Int)*(u*v)=u*((s+1:Int)*v) := by grind
  rw [flip (p:Int),flip (q:Int)] at z
  rw [← m,← h,Int.mul_sub] at z
  rw [Int.add_mul]
  omega
theorem lower_ratioT (t s p q : Nat) (hs : s+1<t)
    (e : p*(s*s)+(2*q+5*p)*s+(4*q+6*p)<q*(10*t)) :
    ((p:Int)+q)*rawT t s 0 < (q:Int)*rawT t s 1 := by
  obtain ⟨_,_,m,h⟩ := raw_ratio _ _ hs
  have b : (p:Int)*(s*s:Int)+(2*q+5*p:Int)*s+(4*q+6*p:Int) < (q:Int)*(10*t:Int) := by
    exact_mod_cast e
  have a : (p:Int)*((s+2)*(s+3) : Int) < (q:Int)*(10*t-4-2*(s:Int)) := by grind
  have z := Int.mul_lt_mul_of_pos_left a (show 0<(s:Int)+1 by omega)
  have flip (u v : Int) : (s+1:Int)*(u*v)=u*((s+1:Int)*v) := by grind
  rw [flip (p:Int),flip (q:Int)] at z
  rw [← m,← h,Int.mul_sub] at z
  rw [Int.add_mul]
  omega
theorem bufferT (p q u v n s : Nat) (_hv : 0<v) (r : p*u<q*v) (sq : v*(s*s)<u*n)
    (sm : v*((2*q+5*p)+(4*q+6*p))*(s+1)<n) :
    p*(s*s)+(2*q+5*p)*s+(4*q+6*p) < q*n := by
  have h := Nat.mul_le_mul_left p (Nat.le_of_lt sq)
  have b := Nat.mul_le_mul_right n (show p*u+1≤q*v by omega)
  have m := Nat.mul_le_mul_left (v*(4*q+6*p)) (Nat.zero_le s)
  apply Nat.lt_of_mul_lt_mul_left (a:=v)
  rw [Nat.mul_assoc] at m
  grind
def laterT (P : Nat → Prop) := ∃ K : Nat, ∀ t, K ≤ t → P t
theorem lower_limitT (s : Nat → Nat) (ok : laterT (fun t => s t+1<t))
    (p q u v : Nat) (hv : 0<v) (r : p*u<q*v)
    (a : laterT (fun t => v*(s t*s t)<u*(10*t))) :
    laterT (fun t => ((p:Int)+q)*rawT t (s t) 0 < (q:Int)*rawT t (s t) 1) := by
  let C := v*((2*q+5*p)+(4*q+6*p))
  obtain ⟨i,hi⟩ := ok
  obtain ⟨j,hj⟩ := a
  refine ⟨i+j+C*(2*C*u+1)+1,?_⟩
  intro t ht
  have w := hj t (by omega)
  have l : s t*s t<u*(10*t) := Nat.lt_of_le_of_lt
    (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (s t*s t) hv) w
  have z := linear_smallT C u (10*t) (s t) l (by omega)
  exact lower_ratioT _ _ _ _ (hi t (by omega)) (bufferT p q u v _ _ hv r w z)
theorem upper_limitT (s : Nat → Nat) (ok : laterT (fun t => s t+1<t))
    (p q : Nat) (a : laterT (fun t => q*(10*t)<p*(s t*s t))) :
    laterT (fun t => (q:Int)*rawT t (s t) 1 < ((p:Int)+q)*rawT t (s t) 0) := by
  obtain ⟨i,hi⟩ := ok
  obtain ⟨j,hj⟩ := a
  exact ⟨i+j,fun t ht => upper_ratioT t _ _ _ (hi t (by omega)) (hj t (by omega))⟩
theorem transfer_small (s : Nat → Nat) (ok : laterT (fun t => s t+1<t))
    (zero : ∀ M : Nat, laterT (fun t => M*(s t*s t)<10*t)) (M : Nat) :
    laterT (fun t => ((M:Int)+1)*rawT t (s t) 0 < rawT t (s t) 1) := by
  have a := lower_limitT s ok M 1 1 (M+1) (by omega) (by omega) (by simpa using zero (M+1))
  simpa using a
theorem transfer_large (s : Nat → Nat) (ok : laterT (fun t => s t+1<t))
    (large : ∀ M : Nat, laterT (fun t => M*(10*t)<s t*s t)) (M : Nat) (_hm : 0<M) :
    laterT (fun t => 0 < rawT t (s t) 0 ∧ rawT t (s t) 0 < rawT t (s t) 1 ∧
      (M:Int)*rawT t (s t) 1 < ((M:Int)+1)*rawT t (s t) 0) := by
  obtain ⟨i,hi⟩ := upper_limitT s ok 1 M (by simpa using large M)
  obtain ⟨j,hj⟩ := ok
  refine ⟨i+j,?_⟩
  intro t ht
  obtain ⟨a,b,_⟩ := raw_ratio t _ (hj t (by omega))
  exact ⟨a,b,by simpa [Int.add_comm] using hi t (by omega)⟩
theorem transfer_finite (s : Nat → Nat) (ok : laterT (fun t => s t+1<t))
    (Lo Hi : Nat → Nat → Prop)
    (dense : ∀ p q, 0<p → 0<q → Hi p q → ∃ u v, 0<u ∧ 0<v ∧ u*q<p*v ∧ Hi u v)
    (low : ∀ p q, 0<p → 0<q → Lo p q → laterT (fun t => p*(10*t)<q*(s t*s t)))
    (high : ∀ p q, 0<p → 0<q → Hi p q → laterT (fun t => q*(s t*s t)<p*(10*t))) :
    ∀ p q : Nat, 0<p → 0<q →
    (Hi q p → laterT (fun t => ((p:Int)+q)*rawT t (s t) 0 < (q:Int)*rawT t (s t) 1)) ∧
    (Lo q p → laterT (fun t => (q:Int)*rawT t (s t) 1 < ((p:Int)+q)*rawT t (s t) 0)) := by
  intro p q hp hq
  constructor
  · intro a
    obtain ⟨u,v,hu,hv,e,l⟩ := dense q p hq hp a
    rw [Nat.mul_comm u p] at e
    exact lower_limitT s ok p q u v hv e (high u v hu hv l)
  · exact fun a => upper_limitT s ok p q (low q p hq hp a)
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
