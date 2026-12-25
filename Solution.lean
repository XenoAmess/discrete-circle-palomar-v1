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
