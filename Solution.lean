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
theorem dTot_flat {α β : Type} (l : List α) (g : α → List β) (f : β → Int) :
    tot (l.flatMap g) f = tot l (fun a => tot (g a) f) := by
  induction l <;> simp_all [tot]
theorem dTot_congr {α : Type} (l : List α) (f g : α → Int)
    (e : ∀ i ∈ l, f i = g i) : tot l f = tot l g := by
  unfold tot
  rw [List.map_congr_left e]
theorem dTot_mul {α : Type} (l : List α) (f : α → Int) (c : Int) :
    tot l (fun i => c * f i) = c * tot l f := by
  induction l <;> simp_all [Int.mul_add]
theorem dTot_add {α : Type} (l : List α) (f g : α → Int) :
    tot l (fun i => f i + g i) = tot l f + tot l g := by
  induction l <;> simp_all only [tc,tn] <;> omega
theorem dTot_zero {α : Type} (l : List α) (f : α → Int)
    (e : ∀ i ∈ l, f i = 0) : tot l f = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [tc,e a (by simp),ih (fun i hi => e i (by simp [hi])),Int.add_zero]
theorem dCut_perm (u : Block) (p : Block × Block) (hp : p ∈ cuts u) :
    u.Perm (p.1 ++ p.2) := by
  induction u generalizing p with
  | nil => simp [cuts] at hp; simp [hp]
  | cons a u ih =>
    simp only [cuts,List.mem_append,List.mem_map] at hp
    rcases hp with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
    · exact (ih _ hv).cons a
    · exact ((ih _ hv).cons a).trans List.perm_middle.symm
variable {α : Type} [DecidableEq α]
theorem dCut_counts (x : Nat → α) (u : Block) (p : Block × Block)
    (hp : p ∈ cuts u) (z : α) :
    dCount x u z = dCount x p.1 z + dCount x p.2 z := by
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
theorem dLocal_balanced (x y : Nat → α) (k : Nat) (t h : Block)
    (ds : DShape) (hd : ds ∈ dShapes k t h) (hl : dLocal x y ds) (z : α) :
    dCount x t z = dCount y h z := by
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
theorem dTail_counts (x : Nat → α) (a : Nat) (t : Block) (p : Block × Block)
    (hp : p ∈ cuts t) (z : α) :
    dCount x (a::t) z = dCount x (a::p.1) z + dCount x p.2 z := by
  have cp : (a::t).Perm ((a::p.1)++p.2) := (dCut_perm t p hp).cons a
  unfold dCount
  rw [(cp.map x).count_eq,List.map_append,List.count_append]
theorem dRefinements_one (x y : Nat → α) (k : Nat) (t h : Block)
    (lk : t.length ≤ k)
    (bal : ∀ z, dCount x t z = dCount y h z) (cap : ∀ z, dCount x t z ≤ 3) :
    tot (dShapes k t h) (dTerm x y) = 1 := by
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
theorem dRefinements_zero (x y : Nat → α) (k : Nat) (t h : Block)
    (bal : ¬ ∀ z, dCount x t z = dCount y h z) :
    tot (dShapes k t h) (dTerm x y) = 0 := by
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
theorem dFree_add (u : Block) (f g : DStarts n → Int) :
    dFree n u (fun x => f x + g x) = dFree n u f + dFree n u g := by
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
theorem dFree_tot {β : Type} (u : Block) (l : List β) (f : DStarts n → β → Int) :
    dFree n u (fun x => tot l (f x)) = tot l (fun i => dFree n u (fun x => f x i)) := by
  induction l with
  | nil => simp [dFree_zero]
  | cons a l ih => simp only [tc,dFree_add,ih]
theorem dFree_mul (u : Block) (f : DStarts n → Int) (c : Int) :
    dFree n u (fun x => c * f x) = c * dFree n u f := by
  induction u generalizing f with
  | nil => rfl
  | cons a u ih =>
    rw [dFree,dFree,← smul]
    congr 1
    funext p
    exact ih _
def dFlux (b : Times) (u : Block) (x : DStarts n) (z : Fin n) :=
  tot u (fun i => hit (x i) z - hit (dEnd b x i) z)
theorem dFlux_cons (b : Times) (a : Nat) (u : Block) (ha : a ∉ u)
    (x : DStarts n) (p z : Fin n) :
    dFlux b (a::u) (dUpd a p x) z =
    (hit p z - hit (p + Fin.ofNat n (b a)) z) + dFlux b u x z := by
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
theorem dFlux_zero (b : Times) (u : Block) (x : DStarts n) :
    (∀ z, dFlux b u x z = 0) ↔ ∀ z, dCount x u z = dCount (dEnd b x) u z := by
  have eq (z : Fin n) : dFlux b u x z =
      outCount x u z - outCount (dEnd b x) u z := by
    unfold dFlux outCount
    induction u <;> simp_all only [tn,tc,hit] <;> omega
  simp only [eq,out_count_eq,dCount,Int.sub_eq_zero,Int.ofNat_inj]
theorem dFlux_cap (b : Times) (u : Block) (x : DStarts n)
    (pos : ∀ i, 0 < b i) (mass3 : (u.map b).sum ≤ 3*n)
    (bal : ∀ z, dCount x u z = dCount (dEnd b x) u z) (z : Fin n) :
    dCount x u z ≤ 3 := by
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
theorem dExpansion (b : Times) (u : Block) (nd : u.Nodup)
    (pos : ∀ i, 0 < b i) (mass3 : (u.map b).sum ≤ 3*n) :
    Bal (u.map fun i => Fin.ofNat n (b i)) (fun _ => (0 : Int)) =
    tot (dShapes u.length u u) (fun ds => dProd ds * dAssignments n b u ds) := by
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
theorem dUnanchor (as : List Nat) (a : Nat) (m : a + as.sum = 2*n+1) :
    Bal (((a::as) ++ [n-1]).map (Fin.ofNat n)) (fun _ => 0) =
      (n:Int) * placements as (arc (0 : Fin n) a) := by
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
theorem dCoverage_expansion (b : Times) (u : Block) (nd : u.Nodup)
    (pos : ∀ i, 0 < b i) (as : List Nat) (a : Nat) (m : a + as.sum = 2*n+1)
    (labels : u.map b = (a::as) ++ [n-1]) :
    (n:Int) * placements as (arc (0 : Fin n) a) =
    tot (dShapes u.length u u) (fun ds => dProd ds * dAssignments n b u ds) := by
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
theorem dShape_data (k : Nat) (u v : Block) (ds : DShape) (h : ds ∈ dShapes k u v) :
    u.Perm (ds.flatMap Prod.fst) ∧ v.Perm (ds.flatMap Prod.snd) ∧
    ∀ w ∈ ds, w.1 ≠ [] ∧ w.1.length=w.2.length := by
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
theorem dShape_support (u : Block) (ds : DShape) (hd : ds ∈ dShapes u.length u u)
    (v : DVtx) (hv : v ∈ ds) : v.1 ⊆ u ∧ v.2 ⊆ u := by
  obtain ⟨p,q,_⟩ := dShape_data _ _ _ _ hd
  exact ⟨fun _ h => p.mem_iff.mpr (List.mem_flatMap.mpr ⟨v,hv,h⟩),
    fun _ h => q.mem_iff.mpr (List.mem_flatMap.mpr ⟨v,hv,h⟩)⟩
theorem dLocal_pair {A B : Type} (x y : Nat → A) (z w : Nat → B) (ds : DShape) :
    dLocal (fun i => (x i,z i)) (fun i => (y i,w i)) ds ↔
      dLocal x y ds ∧ dLocal z w ds := by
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
theorem dMono_map {A B : Type} (x : Nat → A) (g : A → B) (ds : DShape) (h : dMono x ds) :
    dMono (fun i => g (x i)) ds := by
  intro v hv
  obtain ⟨a,t,r⟩ := h v hv
  exact ⟨g a,fun i hi => congrArg g (t i hi),fun i hi => congrArg g (r i hi)⟩
theorem dMono_eq {A : Type} (x y : Nat → A) (u : Block) (ds : DShape)
    (hd : ds ∈ dShapes u.length u u) (eq : ∀ i ∈ u, x i = y i) (h : dMono x ds) :
    dMono y ds := by
  intro v hv
  obtain ⟨a,t,r⟩ := h v hv
  obtain ⟨p,q⟩ := dShape_support u ds hd v hv
  exact ⟨a,fun i hi => (eq i (p hi)).symm.trans (t i hi),
    fun i hi => (eq i (q hi)).symm.trans (r i hi)⟩
theorem dPerm_pair (u r s : Block) (p : u.Perm (r++s))
    (d : ∀ i ∈ s, i ∉ r) (x y : Nat → α) :
    (u.map (fun i => (dFlag r i,x i))).Perm (u.map (fun i => (dFlag r i,y i))) ↔
    (r.map x).Perm (r.map y) ∧ (s.map x).Perm (s.map y) := by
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
theorem dColor_cap (b : Times) (u : Block) (x : DStarts n) (c : Nat → α)
    (pos : ∀ i, 0 < b i) (mass3 : (u.map b).sum ≤ 3*n)
    (bal : (u.map fun i => (c i,x i)).Perm (u.map fun i => (c i,dEnd b x i)))
    (z : α × Fin n) : dCount (fun i => (c i,x i)) u z ≤ 3 := by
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
theorem dRefine_congr (b : Times) (u : Block) (x : DStarts n) (P Q : DShape → Prop)
    (e : ∀ ds ∈ dShapes u.length u u, P ds ↔ Q ds) :
    dRefine b u x P = dRefine b u x Q := by
  apply dTot_congr
  intro ds hd
  by_cases p : P ds
  · simp only [p,(e ds hd).mp p,ite_true]
  · simp only [p,mt (e ds hd).mpr p,ite_false]
theorem dRefine_sub (b : Times) (u : Block) (x : DStarts n) (P Q : DShape → Prop) :
    dRefine b u x (fun d => P d ∧ ¬Q d) =
      dRefine b u x P - dRefine b u x (fun d => P d ∧ Q d) := by
  unfold dRefine
  have s {A : Type} (l : List A) (f g : A → Int) :
      tot l f - tot l g = tot l (fun i => f i - g i) := by
    induction l <;> simp_all only [tc,tn] <;> omega
  rw [s]
  apply dTot_congr
  intro d _
  by_cases p : P d <;> by_cases q : Q d <;> simp [p,q]
theorem dCut_filter (u : Block) (c : Nat → Bool) :
    (u.filter c,u.filter fun i => !c i) ∈ cuts u := by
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
theorem dCut_disjoint (u : Block) (p : Block × Block) (m : p ∈ cuts u)
    (nd : u.Nodup) : ∀ i ∈ p.2, i ∉ p.1 := by
  have h := (List.nodup_append.mp ((dCut_perm _ _ m).nodup nd)).2.2
  exact fun i hi hi' => h _ hi' _ hi rfl
theorem dTests_eq (r : Block) (ds : DShape) (nd : r.Nodup)
    (m : dMono (dFlag r) ds) : dConn r ds ↔ dNone (dTests r) ds := by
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
theorem dMass_cut (b : Times) (u r s : Block) (p : u.Perm (r++s)) :
    (u.map b).sum = (r.map b).sum + (s.map b).sum := by
  rw [(p.map b).sum_nat,List.map_append,List.sum_append]
theorem dMono_full (r : Block) (ds : DShape) (h : ds ∈ dShapes r.length r r) :
    dMono (dFlag r) ds := by
  intro v hv
  obtain ⟨p,q⟩ := dShape_support r ds h v hv
  exact ⟨true,fun _ hi => by simp [dFlag,p hi],fun _ hi => by simp [dFlag,q hi]⟩
theorem dFactor_base (b : Times) (u r s : Block) (p : u.Perm (r++s))
    (d : ∀ i ∈ s, i ∉ r) (x : DStarts n) (c : Nat → List Bool)
    (flatS : ∀ i ∈ s, ∀ j ∈ s, c i=c j)
    (pos : ∀ i, 0 < b i) (m : (u.map b).sum ≤ 3*n) :
    dRefine b u x (fun ds => dMono (dFlag r) ds ∧ dMono c ds) =
    dRefine b r x (dMono c) * dRefine b s x (fun _ => True) := by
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
theorem dFactor_tests (b : Times) (u r s : Block) (p : u.Perm (r++s))
    (d : ∀ i ∈ s, i ∉ r) (x : DStarts n) (c : Nat → List Bool)
    (flatS : ∀ i ∈ s, ∀ j ∈ s, c i=c j)
    (pos : ∀ i, 0 < b i) (m : (u.map b).sum ≤ 3*n)
    (l : List (Block × Block)) (sub : ∀ a ∈ l, a.1 ⊆ r) :
    dRefine b u x (fun ds => (dMono (dFlag r) ds ∧ dMono c ds) ∧ dNone l ds) =
    dRefine b r x (fun ds => dMono c ds ∧ dNone l ds) * dRefine b s x (fun _ => True) := by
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
theorem dFactor (b : Times) (u r s : Block) (p : u.Perm (r++s))
    (nd : u.Nodup) (x : DStarts n) (pos : ∀ i, 0 < b i) (m : (u.map b).sum ≤ 3*n) :
    dRefine b u x (fun ds => dMono (dFlag r) ds ∧ dConn r ds) =
    dRefine b r x (dConn r) * dRefine b s x (fun _ => True) := by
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
theorem dCut_eq (u : Block) (p : Block × Block) (c : Nat → Bool)
    (m : p ∈ cuts u) (t : ∀ i ∈ p.1, c i=true) (h : ∀ i ∈ p.2, c i=false) :
    p=(u.filter c,u.filter fun i => !c i) := by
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
theorem dRoot_unique (a : Nat) (u : Block) (nd : (a::u).Nodup)
    (ds : DShape) (hd : ds ∈ dShapes (a::u).length (a::u) (a::u)) :
    ∃ p ∈ cuts u, (dMono (dFlag (a::p.1)) ds ∧ dConn (a::p.1) ds) ∧
      ∀ q ∈ cuts u, (dMono (dFlag (a::q.1)) ds ∧ dConn (a::q.1) ds) → q=p := by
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
theorem dTot_one {β : Type} (l : List β) (nd : l.Nodup) (p : β → Prop)
    (a : β) (ha : a ∈ l) (pa : p a) (u : ∀ i ∈ l, p i → i=a)
    (f : β → Int) (w : Int) (h : ∀ i ∈ l, p i → f i=w) (z : ∀ i ∈ l, ¬p i → f i=0) :
    tot l f = w := by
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
theorem dTot_swap {A B : Type} (l : List A) (r : List B) (f : A → B → Int) :
    tot l (fun i => tot r (f i)) = tot r (fun j => tot l (fun i => f i j)) := by
  induction l with
  | nil => simp only [tn]; exact (dTot_zero _ _ (fun _ _ => rfl)).symm
  | cons a l ih => simp only [tc,dTot_add,ih]
theorem dRefine_split (b : Times) (a : Nat) (u : Block) (nd : (a::u).Nodup)
    (x : DStarts n) (pos : ∀ i, 0 < b i) (m : ((a::u).map b).sum ≤ 3*n) :
    dRefine b (a::u) x (fun _ => True) =
      tot (cuts u) (fun p => dRefine b (a::p.1) x (dConn (a::p.1)) *
        dRefine b p.2 x (fun _ => True)) := by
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
theorem dRefine_dep (b : Times) (u : Block) (P : DShape → Prop) :
    dDepends (n:=n) u (fun x => dRefine b u x P) := by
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
theorem dFree_perm (u v : Block) (p : u.Perm v) (f : DStarts n → Int) :
    dFree n u f = dFree n v f := by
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
theorem dFree_pair (u v : Block) (d : ∀ i ∈ v, i ∉ u) (f g : DStarts n → Int)
    (hf : dDepends u f) (hg : dDepends v g) :
    dFree n (u++v) (fun x => f x*g x) = dFree n u f * dFree n v g := by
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
theorem dComponent_product (b : Times) (a : Nat) (u : Block) (nd : (a::u).Nodup)
    (pos : ∀ i, 0 < b i) (m : ((a::u).map b).sum ≤ 3*n) :
    dAll n b (a::u) = tot (cuts u) fun p => dJoined n b (a::p.1) * dAll n b p.2 := by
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
theorem dRigid (b : Times) (u : Block) (ds : DShape)
    (k : dConn u ds) (x y : DStarts n) (p : dLocal x (dEnd b x) ds)
    (q : dLocal y (dEnd b y) ds) (a : Nat) (m : a∈u) (e : x a=y a) :
    ∀ i ∈ u, x i=y i := by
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
theorem dShift (b : Times) (ds : DShape) (ok : dOK n b ds) (a : Nat) (p : Fin n) :
    ∃ x : DStarts n, dLocal x (dEnd b x) ds ∧ x a=p := by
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
theorem dConnected_assignments (b : Times) (a : Nat) (u : Block)
    (nd : (a::u).Nodup) (ds : DShape) (hd : ds ∈ dShapes (a::u).length (a::u) (a::u))
    (k : dConn (a::u) ds) (ok : dOK n b ds) :
    dAssignments n b (a::u) ds = n := by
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
theorem dJoined_H (b : Times) (a : Nat) (u : Block) (nd : (a::u).Nodup) :
    dJoined n b (a::u) = (n:Int) * dH n b (a::u) := by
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
theorem dAll_bal (b : Times) (u : Block) (nd : u.Nodup)
    (pos : ∀ i, 0 < b i) (mass3 : (u.map b).sum ≤ 3*n) :
    dAll n b u = Bal (u.map fun i => Fin.ofNat n (b i)) (fun _ => 0) := by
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
theorem dSum_mod (b : Times) (u : Block) (x : DStarts n)
    (bal : ∀ z, dCount x u z=dCount (dEnd b x) u z) : n ∣ (u.map b).sum := by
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
theorem dAll_zero (b : Times) (u : Block) (bad : ¬n ∣ (u.map b).sum) :
    dAll n b u=0 := by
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
theorem dRemove_sum (u : Block) (f : Fin n → Nat → Block → Int) :
    S (fun x => dRemove u (f x)) = dRemove u (fun b s => S (fun x => f x b s)) := by
  induction u generalizing f with
  | nil => simp [dRemove,scon]
  | cons a u ih =>
    rw [dRemove]
    simp only [dRemove,sadd]
    rw [ih (fun x b s => f x b (a::s))]
theorem dBal_remove (u : Block) (f : Profile n) :
    f 0 * Bal (u.map (Fin.ofNat n)) f =
    dRemove u (fun b s => diffB (s.map (Fin.ofNat n)) f (Fin.ofNat n b)) := by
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
theorem dRemove_const (u : Block) (f : Nat → Block → Int) (c : Int)
    (h : ∀ b s, u.Perm (b::s) → f b s=c) : dRemove u f = u.length * c := by
  induction u generalizing f with
  | nil => simp [dRemove]
  | cons a u ih =>
    rw [dRemove,h a u (.refl _),ih,List.length_cons,Int.natCast_add,Int.natCast_one,
      Int.add_mul,Int.one_mul,Int.add_comm]
    intro b s p
    exact h _ _ ((p.cons a).trans (.swap _ _ _))
theorem dBad_tile (u : Block) (f : Profile n) (m : S f + u.sum = (n:Int))
    (hi : 2 ≤ f 0) : Bal (u.map (Fin.ofNat n)) (D f) = 0 := by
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
theorem dSimple_count (u : Block) (a : Nat) (ha : 0<a)
    (m : a + u.sum = n) (pos : ∀ i∈u, 0<i) :
    Bal (u.map (Fin.ofNat n)) (dif 0 (Fin.ofNat n a)) = factorial u.length := by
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
theorem dAll_n (b : Times) (u : Block) (nd : u.Nodup)
    (pos : ∀ i, 0 < b i) (m : (u.map b).sum=n) :
    dAll n b u = (n:Int) * dC u := by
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
theorem dMass_pos (b : Times) (u : Block) (pos : ∀ i, 0<b i) (ne : u≠[]) :
    0 < (u.map b).sum := by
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
theorem dProper_n (b : Times) (r s : Block) (pos : ∀ i, 0<b i)
    (hr : r≠[]) (hs : s≠[]) (lt : (r.map b).sum+(s.map b).sum≤3*n)
    (div : n ∣ (r.map b).sum) : (r.map b).sum=n ∨ (r.map b).sum=2*n := by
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
theorem dH_n (b : Times) (u : Block) (nd : u.Nodup)
    (pos : ∀ i, 0<b i) (m : (u.map b).sum=n) : dH n b u = dC u := by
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
theorem dAll_two (b : Times) (u : Block) (nd : u.Nodup)
    (pos : ∀ i, 0<b i) (m : (u.map b).sum=2*n) :
    dAll n b u = (n:Int)*dH n b u + (n:Int)^2*dPairC n b u := by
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
theorem dAll_three (b : Times) (u : Block) (nd : u.Nodup)
    (pos : ∀ i, 0<b i) (m : (u.map b).sum=3*n) :
    dAll n b u = (n:Int)*(dH n b u + (n:Int)*dLinear n b u + (n:Int)^2*dQuad n b u) := by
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
theorem dQuadratic_formula (b : Times) (u : Block) (nd : u.Nodup)
    (pos : ∀ i, 0 < b i) (as : List Nat) (a : Nat) (m : a + as.sum = 2*n+1)
    (labels : u.map b = (a::as) ++ [n-1]) :
    placements as (arc (0 : Fin n) a) =
      dH n b u + (n:Int)*dLinear n b u + (n:Int)^2*dQuad n b u := by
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
theorem dQuad_positive (n : Nat) (b : Times) (u : Block) :
    0 < dQuad n b u ↔ dTriples n b u ≠ [] := by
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
theorem dInc_unique (ds : DShape) (sel : DVtx → Block)
    (nd : (ds.flatMap sel).Nodup) (v w : DVtx) (hv : v∈ds) (hw : w∈ds)
    (i : Nat) (hi : i∈sel v) (hj : i∈sel w) : v=w := by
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
theorem dInc_exists (ds : DShape) (sel : DVtx → Block) (u : Block)
    (p : u.Perm (ds.flatMap sel)) (nd : u.Nodup) (ne : u≠[]) :
    ∃ f : Nat → DVert ds, dInc ds sel f ∧ ∀ i∈u, i ∈ sel (f i).val := by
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
theorem dInc_sum (ds : DShape) (sel : DVtx → Block) (u : Block)
    (p : u.Perm (ds.flatMap sel)) (f : Nat → DVert ds) (h : dInc ds sel f)
    (g : DVtx → Int) :
    tot u.attach (fun e => g (f e.val).val) =
    tot ds (fun v => (sel v).length * g v) := by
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
theorem dGraph_bal (ds : DShape) (u : Block) (hd : ds ∈ dShapes u.length u u)
    (t h : Nat → DVert ds) (ht : dInc ds Prod.fst t) (hh : dInc ds Prod.snd h) :
    balanced (dEdgeMap u t) (dEdgeMap u h) u.attach := by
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
theorem dGraph_conn (ds : DShape) (u : Block) (hd : ds ∈ dShapes u.length u u)
    (t h : Nat → DVert ds) (ht : dInc ds Prod.fst t) (hh : dInc ds Prod.snd h)
    (k : dConn u ds) : joined (dEdgeMap u t) (dEdgeMap u h) u.attach := by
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
theorem dGraph_test (ds : DShape) (u : Block) (hd : ds ∈ dShapes u.length u u)
    (t h : Nat → DVert ds) (ht : dInc ds Prod.fst t) (hh : dInc ds Prod.snd h)
    (vt : ∀ i∈u, i∈(t i).val.1) (vh : ∀ i∈u, i∈(h i).val.2)
    (k : dConn u ds) (b : Times) :
    dOK n b ds ↔ simpleTest (dEdgeMap u t) (dEdgeMap u h) (dGains n b u) := by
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
theorem dFamily_sub (n m : Nat) (b c : Times) (u r s : Block)
    (eq : dFamily n m b c u) (p : u.Perm (r++s)) : dFamily n m b c r := by
  intro a v h
  apply eq _ (v++s)
  simpa only [List.append_assoc] using p.trans (h.append_right s)
theorem dSubset_perm (u v : Block) (nd : v.Nodup) (sub : v ⊆ u) :
    ∃ w, u.Perm (v++w) := by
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
theorem dCycle_F (b : Times) (u r s : Block) (p : u.Perm (r++s))
    (pos : ∀ i, 0<b i) (m : (u.map b).sum=3*n) :
    n ∣ (r.map b).sum ↔ r=[] ∨ s=[] ∨ (r.map b).sum=n ∨ (s.map b).sum=n := by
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
theorem dCycle_equiv (b c : Times) (u : Block) (eq : dFamily n m b c u)
    (pos : ∀ i, 0<b i) (massB : (u.map b).sum=3*n)
    (pos' : ∀ i, 0<c i) (massC : (u.map c).sum=3*m)
    (r : Block) (nd : r.Nodup) (sub : r ⊆ u) :
    n ∣ (r.map b).sum ↔ m ∣ (r.map c).sum := by
  obtain ⟨s,p⟩ := dSubset_perm _ _ nd sub
  have q := p.trans List.perm_append_comm
  rw [dCycle_F b _ _ _ p pos massB,dCycle_F c _ _ _ p pos' massC,eq _ _ p,eq _ _ q]
theorem dGraph_equiv (b c : Times) (u : Block) (eq : dFamily n m b c u)
    (pos : ∀ i, 0<b i) (massB : (u.map b).sum=3*n)
    (pos' : ∀ i, 0<c i) (massC : (u.map c).sum=3*m)
    (r : Block) (sub : r ⊆ u) (ds : DShape) (t h : Nat → DVert ds) :
    simpleTest (dEdgeMap r t) (dEdgeMap r h) (dGains n b r) ↔
      simpleTest (dEdgeMap r t) (dEdgeMap r h) (dGains m c r) := by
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
theorem dH_invariant (b c : Times) (u : Block) (eq : dFamily n m b c u)
    (pos : ∀ i, 0<b i) (massB : (u.map b).sum=3*n)
    (pos' : ∀ i, 0<c i) (massC : (u.map c).sum=3*m)
    (r : Block) (nd : r.Nodup) (sub : r ⊆ u) : dH n b r=dH m c r := by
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
theorem dFirst_perm (u : Block) (p : Block × Block) (h : p∈dFirst u) :
    u.Perm (p.1++p.2) := by
  cases u with
  | nil => simp [dFirst] at h
  | cons a u =>
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact (dCut_perm u q hq).cons a
omit [NeZero n] [NeZero m] in
theorem dPairs_invariant (b c : Times) (u : Block) (eq : dFamily n m b c u) :
    dPairs n b u=dPairs m c u := by
  apply List.filter_congr
  intro p hp
  have e := dFirst_perm _ _ hp
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,beq_iff_eq,eq _ _ e,eq _ _ (e.trans List.perm_append_comm)]
omit [NeZero n] [NeZero m] in
theorem dTriples_invariant (b c : Times) (u : Block) (eq : dFamily n m b c u) :
    dTriples n b u=dTriples m c u := by
  apply flat_eq
  intro p hp
  have e := dFirst_perm _ _ hp
  have q := dFamily_sub n m b c u p.2 p.1 eq (e.trans List.perm_append_comm)
  simp only [eq _ _ e,dPairs_invariant b c _ q]
theorem dCoefficients_invariant (b c : Times) (u : Block) (nd : u.Nodup)
    (eq : dFamily n m b c u)
    (pos : ∀ i, 0<b i) (massB : (u.map b).sum=3*n)
    (pos' : ∀ i, 0<c i) (massC : (u.map c).sum=3*m) :
    dH n b u=dH m c u ∧ dLinear n b u=dLinear m c u ∧ dQuad n b u=dQuad m c u := by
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
theorem dNodup_flat {A B : Type} (l : List A) (nd : l.Nodup) (f : A → List B)
    (single : ∀ a∈l, (f a).Nodup)
    (left : ∀ a∈l, ∀ b∈l, ∀ x∈f a, x∈f b → a=b) : (l.flatMap f).Nodup := by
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
theorem dCut_recover (u : Block) (nd : u.Nodup) (p q : Block × Block)
    (hp : p∈cuts u) (hq : q∈cuts u) (e : p.1=q.1) : p=q := by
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
theorem dFirst_recover (u : Block) (nd : u.Nodup) (p q : Block × Block)
    (hp : p∈dFirst u) (hq : q∈dFirst u) (e : p.1=q.1) : p=q := by
  cases u with
  | nil => simp [dFirst] at hp
  | cons a u =>
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hq
    rw [dCut_recover u (List.nodup_cons.mp nd).2 _ _ hr hs (List.cons.inj e).2]
theorem dTriples_nd (n : Nat) (b : Times) (u : Block) (nd : u.Nodup) :
    (dTriples n b u).Nodup := by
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
theorem dShapes_nd (k : Nat) (u v : Block) (nd : u.Nodup) (nv : v.Nodup) :
    (dShapes k u v).Nodup := by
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
theorem dCuts_swap (u : Block) (f : Block × Block → Int) :
    tot (cuts u) f = tot (cuts u) (fun p => f (p.2,p.1)) := by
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
theorem dLinear_family (b : Times) (u : Block) (m : (u.map b).sum=3*n) :
    dLinear n b u = tot ((cuts u).filter fun p => (p.1.map b).sum == n)
      (fun p => dC p.1 * dH n b p.2) := by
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
