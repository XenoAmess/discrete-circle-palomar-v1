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
def tabFac : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*tabFac k
def tabBin (m j : Nat) := if j ≤ m then tabFac m / (tabFac j * tabFac (m-j)) else 0
def tabLengths (n : Nat) : Nat → Nat → Nat → List (List Nat)
  | 0, _, t => if t=0 then [[]] else []
  | k+1, b, t =>
    let l := max b (t-k*(n-1))
    let h := min (n-1) (t/(k+1))
    (List.range' l (h+1-l)).flatMap fun a =>
      (tabLengths n k a (t-a)).map (a :: ·)
def tabOrd (n : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | b, x::xs => b ≤ x ∧ x < n ∧ tabOrd n x xs
theorem tab_mass {n b : Nat} {xs : List Nat} (h : tabOrd n b xs) :
    xs.length * b ≤ xs.sum ∧ xs.sum ≤ xs.length * (n-1) := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨le,lt,tail⟩ := h
    obtain ⟨l,u⟩ := ih tail
    have := Nat.mul_le_mul_left xs.length le
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega
theorem tab_domain (n r b t : Nat) (xs : List Nat) (hn : 0 < n) :
    xs ∈ tabLengths n r b t ↔ xs.length=r ∧ xs.sum=t ∧ tabOrd n b xs := by
  induction r generalizing b t xs with
  | zero =>
    cases xs <;> by_cases e : t=0 <;> simp [tabLengths, e, tabOrd, eq_comm]
  | succ k ih =>
    simp only [tabLengths,List.mem_flatMap,List.mem_range'_1,List.mem_map]
    cases xs with
    | nil => simp
    | cons x xs =>
      simp only [List.cons.injEq, List.length_cons, Nat.succ.injEq, List.sum_cons, tabOrd]
      constructor
      · rintro ⟨a,⟨lo,hi⟩,ys,h,eq,eq'⟩
        subst a ys
        obtain ⟨l,s,o⟩ := (ih _ _ _).mp h
        have hx : x ≤ t/(k+1) := by omega
        have hm := (Nat.le_div_iff_mul_le (by omega : 0 < k+1)).mp hx
        rw [Nat.mul_succ] at hm
        exact ⟨l,by omega,by omega,by omega,o⟩
      · rintro ⟨l,s,lo,hi,o⟩
        obtain ⟨a,d⟩ := tab_mass o
        rw [l] at a d
        have hx : x ≤ t/(k+1) := by
          apply (Nat.le_div_iff_mul_le (by omega : 0 < k+1)).mpr
          rw [Nat.mul_comm,Nat.succ_mul]
          omega
        have hlo : max b (t-k*(n-1)) ≤ x := by omega
        have hhi : x ≤ min (n-1) (t/(k+1)) := by omega
        exact ⟨x,⟨hlo,by omega⟩,xs,(ih _ _ _).mpr ⟨l,by omega,o⟩,rfl,rfl⟩
theorem tab_nodup (n r b t : Nat) : (tabLengths n r b t).Nodup := by
  induction r generalizing b t with
  | zero => by_cases h : t=0 <;> simp [tabLengths,h]
  | succ k ih =>
    rw [tabLengths,List.Nodup,List.pairwise_flatMap]
    constructor
    · intro a _
      rw [List.pairwise_map]
      exact (ih a (t-a)).imp (fun h eq => h (List.cons.inj eq).2)
    · apply (List.nodup_range' 1).imp
      intro a b ne u hu v hv e
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
      exact ne (List.cons.inj e).1
def tabRunProd : List Nat → Nat → Nat → Nat
  | [], _, k => tabFac k
  | x::xs, y, k => if x=y then tabRunProd xs x (k+1) else tabFac k * tabRunProd xs x 1
def tabA (r s : Nat) :=
  ((List.range (r-2)).map fun f =>
    if f ≤ s then
      tabBin r f * (2*(2^(r-f-1)-(r-f))-1) * tabBin (s-f+r-1) (r-1)
    else 0).sum
def tabBits (z i w : Nat) := (z >>> i) % (2^w)
def tabSigned (z i w bias : Nat) : Int := (tabBits z i w : Int) - bias
def tabSlack (n r s m₀ z : Nat) :=
  let v := tabBits z 0 12
  let q := tabBits z 12 5
  let k := tabBits z 17 2
  let (skip,m,d,a,b,c,h) :=
    match k with
    | 0 => (19,m₀,0,(m₀:Int),0,0,0)
    | 1 =>
      let u := tabBits z 19 9
      (53,m₀+n*u,tabBits z 28 13,tabSigned z 41 12 2048,(u:Int),0,0)
    | 2 =>
      let u := tabBits z 32 9
      (97,m₀+n*(tabBits z 19 13+n*u),tabBits z 41 17+n*tabBits z 58 14,
        tabSigned z 72 13 2048,tabSigned z 85 12 2048,(u:Int),0)
    | _ =>
      let u := tabBits z 42 5
      (125,m₀+n*(tabBits z 19 13+n*(tabBits z 32 10+n*u)),
        tabBits z 47 17+n*(tabBits z 64 15+n*tabBits z 79 10),
        tabSigned z 89 12 2048,tabSigned z 101 12 2048,tabSigned z 113 12 2048,u)
  let ok := k ≤ s+1 && v ≤ m && m ≤ v+d &&
    ((v == m) == (q == 0)) && ((v+d == m) == (q ≤ 1)) &&
    n*d ≤ (r*(r-1)/2+(r-1)*s)*m && a+n*(b+n*(c+(n:Int)*h)) == (v:Int)
  (z >>> skip,ok,q,v,a,b,c)
def tabWeight (n t : Nat) : List Nat → Nat
  | [] => if t=n then 1 else 0
  | a::xs => tabWeight n t xs + tabWeight n (t+a) xs
def tabOld (n r book z : Nat) (xs : List Nat) :=
  let sig := book >>> (89*tabBits z 0 7)
  let v := tabBits z 7 14
  let q := tabBits sig 0 6
  let t := tabBits sig 6 7
  let a := tabSigned sig 13 15 16384
  let b := tabSigned sig 28 14 8192
  let c : Int := tabBits sig 42 11
  let e := tabBits sig 53 14
  let f := tabBits sig 67 12
  let g := tabBits sig 79 10
  let ok := 2*t == xs.count 1 * tabWeight n 0 xs.tail &&
    a+n*(b+n*c) == (v:Int) && ((c == 0) == (t == 0)) &&
    (t != 0 || (a+e+g == (tabFac r:Int)+f && ((e == 0) == (q == 0)) &&
      ((f == 0) == (q ≤ 1)) && (g == 0 || (r ≥ 5 && q ≥ 4)))) &&
    (r != 4 || ((v:Int) == 24+(2*(n:Int)-12)*q+(q:Int)*((q:Int)-1)))
  (z >>> 21,ok,q,v,a,b,c,if t=0 then 1 else 0,if g=0 then 0 else 1)
abbrev TabCounts := Nat × Nat × Nat × Nat × Nat × Nat × Nat
def tabPlus : TabCounts → TabCounts → TabCounts
  | (a,b,c,d,e,f,g), (i,j,k,l,m,n,o) => (a+i,b+j,c+k,d+l,e+m,f+n,g+o)
def tabResidue (n s t : Nat) : List Nat → Nat
  | [] => if t%n ≤ s then 1 else 0
  | a::xs => tabResidue n s t xs + tabResidue n s (t+a) xs
def tabRows (n r s m₀ book : Nat) (new : Bool) :
    List (List Nat) → Nat → Option TabCounts
  | [], z => some (z,0,0,0,0,0,0)
  | a::xs, z =>
    let (z₁,ok,q,v,c,b,h) := if new then tabSlack n r s m₀ z else (z,true,0,0,0,0,0)
    let (z₂,ok',q',v',c',b',h',p,j) :=
      if s=1 then tabOld n r book z₁ a else (z₁,true,0,0,0,0,0,0,0)
    let agree := !new || s != 1 || (q == q' && v == v' && c == c' && b == b' && h == h')
    if ok && ok' && agree && tabResidue n s 0 a.tail == (if new then q else q')+1 then
      let w := tabFac r / tabRunProd a 0 0
      let u := if q=0 then w else 0
      (tabRows n r s m₀ book new xs z₂).map (tabPlus (0,w,u,v*w,v*u,p,j))
    else none
def tabMean (n r s m₀ z lists gen total hits : Nat) :=
  let u := tabA r s
  let b := tabFac (r-1)*tabBin (n-r*s-1) (r-1)
  let lo := b*u
  let hi := lo+(n^(r-1)-b)*r*m₀
  lists == tabBits z 0 11 && gen == tabBits z 11 9 && total == tabBits z 20 22 &&
    hits == tabBits z 42 12 && u == tabBits z 54 14 && b == tabBits z 68 10 &&
    lo == tabBits z 78 15 && hi == z >>> 93 &&
    lists+r*tabBin (n+s) (r-1) == tabBin (2*n+s-1) (r-1)+tabBin r 2*tabBin (s+1) (r-1) &&
    lo ≤ total && total ≤ hi && hits == gen*m₀
def tabNew (n r : Nat) : Bool := n ≤ [0,0,0,12,11,8,5][r]?.getD 0
def tabKeys (r : Nat) :=
  (List.range' 2 ([0,0,0,16,16,10,10,8,6][r]?.getD 0 - 1)).flatMap fun n =>
    ((List.range n).filter fun s => (tabNew n r || s == 1) &&
      r ≤ 2*n+s && 2*n+s ≤ r*(n-1)).map (n,·)
def tabScan (r book : Nat) : List (Nat × Nat) → List Nat → Option TabCounts
  | [], [] => some (0,0,0,0,0,0,0)
  | (n,s)::ks, z::zs =>
    let new := tabNew n r
    let m₀ := tabFac (r-1)*tabBin (s+r-1) (r-1)
    let xs := tabLengths n r 1 (2*n+s)
    match tabRows n r s m₀ book new xs z with
    | none => none
    | some (w,l,g,t,h,p,j) =>
      if (if new then tabMean n r s m₀ w l g t h else w == 0) && !xs.isEmpty then
        let a := if new then xs.length else 0
        let c := (if s=0 then a else 0, if s=1 then a else 0, if 1<s then a else 0,
            if new then 1 else 0, if s=1 then xs.length else 0, p, j)
        (tabScan r book ks zs).map (tabPlus c)
      else none
  | _, _ => none
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
theorem tab_check_3 :
    tabScan 3 2199157522432
      (tabKeys 3) [228461378997676931878690139689975810,
      342692544329713282687126182760546306,
      3136042293543428329414572670877398556737542,
      245004302077633159623085014596148886765570,
      4900066083661573382037159816869739283611654,
      4673067172681401561745363840749010956,
      165561604327459189932512092317150500738617573378,
      7399082226209265012592077350013491937703914777903890438,
      6729216728661193357983685804536889356,
      11215361214435322171072400644484104212,
      107754278465049036268662908877712268521627045115985922,
      10425924108762345985809084668938521895154002959637382997614209794054,
      4802064761988313393998765077423443075399692,
      15265352764092487813559930142204624916,
      22898029146138731581989281671376535582,
      68263984713494771010959356890539777488716661007848479653890,
      14068754749133890072232349089453608309354276852023913025262735633204008133328902,
      3288378683994547218907920628628500901927476789260,
      10453474311811279260267572300294903589502996,
      29907629905160749018856065256142667806,
      41870681867225048432707632401723424810,
      22215180530219806964186320029723839307254326340663552484946375454228482,
      18428838997920212882524912122533341789865285092836062511619108038998431220744642176930021382,
      2137113196299300788540977213415543087154707898684145676,
      6936423786550991110192652734584039739873338327060,
      19845267638829205683193063643717523798491166,
      52992581738206649406710814494500061226,
      70656775650942198950693274051525738552,
      13569509810252098535366341509543261521952047169577061105489887691590694076418,
      25973054990821834888466927723329990367427032876950190311425318402979615079148600170608073924155235648184903876476934,
      1341730927023430286040705439431345548725406954463349476163596,
      4489733029880547475708520098282675662952415616334561300,
      12845229234353678061898648108158236191187360808990,
      34300462585630701408720839581386018508505130,
      87230587223385368999217096941129695288,
      112153612144352616952666223572488290376,
      4289455641315367248976639093365012445954812677986878861558194485545005581005357921075202,
      32746149837343179963986044849282764296973251548031875617104449702906936566385431807256574733058281337973216634580877014279913478,
      430928024518959786841625807240491139564246991018588164187579572111278092,
      2848234912431713606003290611080490091845498722980186818609172,
      8148865449233189349450121885185770776081287862545285150,
      21759818322995119131938332025403726717061337972778,
      55338079638150835737751404360875801015484472,
      135705870694666595407722027415588307016,
      169632338368333243844600693652019740762,
      1341414213296235243186466417430076151252316803835305395188015664387586886784148424713355110598574082,
      44804665101697853698217372482559599776541626274117328258349669399665219061121156315661253964898602401616987754200253966226511384599609780439151110258694,
      259175469324302605499810047282780242978094508554000215591615653981146195165196,
      920951843976477888824073550858708536105367721633004080690103233143635988,
      5084452405663222232826191172395949829144920274519664033267742,
      13576952682358762897590761304679606263640413280335298602,
      34527976181942654489660326352173511428506621313080,
      84673141925671138526140166003642983105167432,
      201876501859834523832826916473136480346,
      246737946717575528621725092713232597102,
      2650271860915679119115126798412236208530982873408136597647934761197372160,
      11656018911377308088555067451467508983672430227480632061131356488995106025822671078144,
      51263713306545214010224933477506066730454308663164062900191486853479797027799965466617386958324480,
      472824299816929204634226606500512628677003718113965960928408680591721190727070687202678212326901080213769451049321216] =
      some (53,41,95,55,102,102,0) := by
  decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
theorem tab_check_4 :
    tabScan 4 322800964622853028071484372692435557056021315457029094536893566219127864530887106231715684368878105408551083717968166916
      (tabKeys 4) [17126972312472654387637264461150084105571545091,
      57803531554592510997798669598295810846567309317,
      484891167227108535625688159828134085992116808331706380,
      578035315545927706126413299981504007736138035218,
      10377875275135723689633814789887922402295052626169666787377802280673396162437127,
      21711016731996992329989332593482678609477368374886728223670503314637242642450,
      12341284179909171005303105868856565404758303053081585664971653153,
      2740315569995472178301739906463619751054117335082,
      5156257515531230655416685348590011257153299560574753704059922939039612131914107538828828681,
      15130370379415553409470984832009659515821989672917516155917950912085221751944145020973409447890972020043280473949251711000,
      1955554537281116839932263607602299964920389284281249462728047466348972968460898446291682810015789,
      434220334639938102364954710986459318003613294943175850933270043110279993010307144,
      84364247323597464453985211298539603587782997771403928644130861140,
      6053131530873555117137114607214660763253891636286658805722366892335522322632264390541106319300365476339135424276761134237085103979309965323,
      176218838704776215595641663367475416900539184382551548751252242076148004780240866777069688730692425744509947880427305684040020058725951540117612761522915608077615679491795612694723412766750,
      2469351880621055993951279731314866902225640710009708523773865234717645621463555089733916617079332802807614803082168385279446872120171845885505593,
      60874223745497949505728837013268095240768821720837139055966324288359152028040513129940495963289507875639959629916,
      106529891554621422314960421887783347139513552375882224841173600921427637490414831676889962168554795679269667881095,
      2100931667121872053032670025894410150580197216264125182839075302945805947277308054,
      680112049816933341508159407543554671417370886261422562308095601364716125398459410798293235484690536318106551475639747993632775876610998595104820284338756746616845,
      2073726930765535355234331360448284757836156437075951470198127214548334041468947131701784976868380281527981343070767612921440098543576525052787598453937327770182651356708294779811664754337119693829846101933070349193267972883641729960018462858834653663465496695780028452,
      25809668744532044528447901881610931434081676674436436734291482718379280566613562193805052627378963768580430111116698908259931784638072810646882000651711817569101885487414875496342903380125839982089332871802949,
      636257457789562679190151673270950022836829054369997211009940044642177870503661342787708430611489907235034650603494200566739471910104596559743557009426003747189160227391135690864,
      123617843864802208084606803690002059959412212868696529628790853336671908460371128314738402860000054367296449782677943214708862742569778581559788234621585103925413,
      2437932105316439374667719348059650857319897276596109271947808326791680753592495993053025864380746533809239376014234549755991703780,
      405997253369278964982447344334105085135331999885086855398435085379290810432197536879704823116911791809220099338486,
      1732470065364417191452296240844016990570347826045215301268118590809629766518239173525483679250927368189652026233742846113706945269728047639307121157398294165274415168484473755631819390691840068978594710298087352078113928555915985135214607,
      429931984395073669191975036459589436856990881162400737858431965978501431555910892133287367901793037020525422189119326687032005726932905638606059215141418101594652660894574878851784061756924668738291688481720603121563346525574379111993678821098537813950856104341698122699602764393436616580554570176176332508848114415766145618425871919308474492840812075930623658532417578,
      2284057971421877692190950621423358016629347919225950910100109281334970816542489051027386202456349399917283587645922389521057888721707212305724303535659731337014759872554861624747615914715681965989384401809960168504233553218772944322382323785572742992534501196385039000144345479610301034577,
      56306376216035326739946548062020390897777188902538484593464994424422098104328645727863681018389521626883714416506571970345661353611927510313445904569701771223238526469349185194331135946411411607731324223922969187950238803178497479416151697181940775955607684,
      10939711178943525955721850822031550948195826282692620820030937503230638392503928690181480757301372179758586623387420605347413041700599739606777611349173401711152021271407850677940492472401091672363689425173442042335745290408310355136332574915,
      23952813242516558582288282733524343564346675037681844407748777968426873065782912366532649249412566445965105272243140791363219680885189067620920129338859454909067726578836249395615802581270540558,
      3988944714958235633324670873769576967366063347467295143834203602741923380081109758390182747695379793282550274450596041649816430833934603016000324545436599744996337536955194163557,
      7798133514714803105249672697507630654715996377905035055462846576302027078730302749402565800832755896885752446017264371798771921274,
      48636411560710691629392116512938543396111845930149562879233333880794458161282771521756365901318872194074334882178186968861801873488837627841884045636289851121820932653426505337636578494738745855192082682582833331878463360674220114970332500276664699996509637567559171710993,
      1754380203697959943882716703177506442010820345279718344776750000832710939355862563456543126658492636411937437778994645767539187385931653271466282975437197541500008078709266393885613625376490071461264951619740101997472246758572816737795250900412557643859328056977210455378612112284971721192376662231538843622907056616612779634740292390131262353393026194536925371364814019262880422392245512572563562822337586969468433125087989225037121452133232848562757214636712360621557920332877235535644867926683368435760,
      910485908389242446313968810273621032506939908328302761684696922683189313216346616602221191779776608530395133520231083169122125563576378632016246890552234440508685953103739248290757947012226569752205907972898360718372595631490004104905379533856948482367028277321838583049172719638368397648300597235208726620264763686176542280688138087522585933904280908655180953151762017401718237529632813149,
      42810841672594133157161192614923834585526605725904941172014106041913273057899439237504725052042619359293091190325241048630040389813922845879064129884107937263006097869255939990288639627584466883235749599097204047181632950732920835190376304488481860757265732116488260923633185075712466872033240576710548521696770088012698488506682174473998101050116157592,
      8317676872486827216509407207105734594741265969024367405896973831044127274257502288922399658271039456938005061293436254407749678841339667349356582627826078209911845136625409772113170096773249591696957865657024115692471003306632434227703479583540339029411483137711529381356534656406092778448009947835266189656270931471901321742970113896673,
      18211793481509122714072730102873872671376873817329157614163935844283650816325250126794245251331777948771368348592927421896341008643648040979680188258275016129635896443665956808235615786191032970453247318713596599867951310620248229612686405759008024683115208855539736109877241858275373363512,
      336716528707533021469981161824825263866010978711914954786214233561676017215344697045596495404465301625915260290111653347551712893080708181015758536198503364796112375260973589481193085307542328569037809100555625188120700155953681103305076474406355430543602077,
      658259423257044100644900405602328170394264602111924514811190046585040916113071469316366239594845670070217072298085589656949961701098870404919985902708690054265936826322928370733230418034231493737559572818838032,
      11156301502947153573119179621570848696716634069331237152640318786191656443806048917307867770771429741431415231826369794266599030805321853513060492422135009497521930685599894893096,
      285311916963206682330019030149312514055161917440898452496912813417042745334216610442949138412606790267938362366437536288672339097119695785770028793569473985593573162104399552319735054459882088696741988317648163218576833535733528360597723287398805047151845225034833166046552561902282164202974971202745255891083229194367154593032748522136838197782630380964616538566479070765075,
      7550981810487764205008406710770988958534576757030793291552329037937662717426661690335780858013185133842650692066750603788357911367262116228618738849247087586182787425848765119296051137704829787786182661810742220174393888263017811772230482614745413364402893516805109097244165773328124268678782592171506150880085737120210713404153011371982438661759317923878215398026267271569879735559859820827203711346496193794667887471417552917155383680223144692388599577150659476693581188602970300483179744943793990893910834226906046725065982876394317408785408262668949858847124782408927989224999507907907823977082879468741130850229447075652006670840530071879773466678,
      54108296577394386655949931183147154865524627365372319495426577624931307210364031818209192484382812926550520385258922250710578931285826617800530839872247359027116582959108043531704934211251330188697311425006692808863943754106270216693044070603431682167225039876126272275290499912606297520606488437389490910692420647569237641164240211530638012627498818498423751240765302953749712072199011505914458109277694314334567891905741001212572137310006003156101745830872263354579524247043656655139463496091684799123854615635964009,
      2544159878373760697294227720343692481995402138296849496631180935813160190513594432199728349851051035158765654349216907321447023844259425881756369524131025027794488016797461974639146991947302715359171074138269022458974132756202729092541238324194047531498534021984632520701564029966245090925731674035281185299215051262099108767408543407162196267722172720550032922102885041034824082510122965411464336419200701480507600733282269776595384563731562177749735953249982861043567117635563692,
      494302353177165234207877460864135372529699222720738897196253876356075104718595847725253629127547066352156803181697590976485787171183793695970230418921780459664090116213060465169255584316639933998203033090524809744296184334198674936030438682282793002685281860490710211728758792162377841776604933056277912361041193961392184472413853160536869442877740533360880051884956299392335750912463534692816209016557323839187195200542673744832616407984400247617541201920322056447,
      120158245925945826650284513234626031868085762071055581438117332199134617755425239417983088530277363771127520883191683930058152269005627281473504282113546196368449586749435024837996491734670584534725860625520962825187625491734666420104358362619092434049889947060391128877342455643463714118466052216789396026914602392328558852236585717210678052486479490217784412158169915331979597228868381003306107023714,
      2221597093380716715395336868011169384062683048091682724663307743188570957728603712076548762467963326055492100885861721409548967940346089217180536459764074632935503747274064523677724423958663215647772185379774975984331122643930956529780985201978314083212728129986195783189421706819027291483960064386997194319350318534386643554548411023694466873584708918649188455706407381,
      482178873233820652567082947664395652331607617551954576298880496065181923330709869445401173300701364797685823061324366639019891497143700533294665251652951165739617459330401427234494401555811948736418102461645208422009563687866612974914115542156483229067317600669615238785254429378915143963225423075287904856,
      8172056028504827916907783040954578592823667797439549715458539435083643205599480997772727372544779639017774550594530694503071563801051503394020836784519182888960061528872059279160110684541583077004285049672556417168261480632063912738682892235294664044441062478199838933140203,
      1655430648337330410964589892465425008698693770283069811448798820286623430406820673071023450830909304424316336672951353338408138805355145656619874564609072253582099870918276079216028663469071497658586441166516998,
      571678201050728608917349250186283410870539831493426160122914048732666195643310310411466011422086571031621933501870970680808192936055701430008606430060995313411669302897306101074820284608687429774647791893322867915790179789114309457267047505727237702344300585839726906962152782096613462662555965245725197996220386159006600713781316767520195418257303853257022065059450884735495902757683040276061404216047571570154364574328124404277269,
      653291532879663572657143426057948171337893602582373861516897397650530151600667443851763644157893008954787906896160635217268924152609584311056962662395712912994197813785466251587929159873020909623435444926702458730424521073286522009785039971302943295986393823721001474415867433764208729951978290855610711699535364065637184847717874862099516661264077057748813766987815082768588709925333914330964387151175376528633271480234756126031953644847582299469417646584672948783341561036118634592710920895910802325418898411297941593468936462405563965541195042322957147425646484095343788978669954284371453482952215815545284634487569159320318657000127569866713484720877243402183979976188643573647816786912344874336950358312955057048542901774444774647248458302727411306759976027996826239898859100250833774995204929671242620860899577982435320143163452,
      49920630453643759765352861763288869071837847575698798995901335703706206368806140885673860760214634488411622427861818231782847893685469719656036959645950109952726927384144194953563399132816782066940412357313586604837071335061468178891765711811317619972067155368592814675226812912546703553020312454306771452615410932665686209485139182991794694935508781536614159440163407618503473227766842529183914532254671195016611330392515846494999670921448695875172132277078247470636625823472800914408677084932416769186926582733145436308062274267345370554907207015031544983702464570151727059995175719170796598553653899760954843137985343391633217079797688886767733,
      692787916667988456856567855057545743956549427200008262807746483657431881008245695240566479204919460361767057045675499359802967536265484388910813252741052710354446040956817039289600243163454105012817989305298768976856764252667904253012174945006372372581483237039787435234259716270660117445371816672361430223978183064382185871663475920146787557916135387458164002902002337598397192961892008553684951646434047951045677758788809090858629823371805338062591647810973075560491969184027748075778492302919943887393373517237759463530393973455315572524906733244389106412148474390281660278776771127808136896938677858040062628918247268192235712,
      256731208508885641403100280798083526470736298326815106522114180437185574819367878175668135853147948327754844018315501281179536833172541361236480248090056932016950275779117232922272896548403142630373307046749077598194148079421886199058298306121211004009188577081508455835051691266775374227254019394590992020656638522937146618383544309760245908043425084565917508153140734232531839974568374061216859185770470702564352017878085673314052379257725387882659936746158566097172959597715642531743120840507659354569054792901437332901204130060278939574767242084183858668545058476112464525396316322171448122084901646381341,
      62407899720880847943925842022287340445953703098015963596180700948792840445498144475784358562244464717941041357732905070737106218554870597765208999494569181637371186222501498538066183613621267286274859331370407276859288254309716465838076101067721239991530335880702937057959262014242251463842192648305248531600292035475607339016806467645609822142955297386406942727389225655518339028718686762632679960099480723705047840441200323845350725515715323272885956970707249672085172575155005108518108785710268892141332422588244256041640933106904535659590028,
      1153855131252098347563455339463109878441542250826892663382950787144062674311064029136179659446381049265403849164523094164736787946098801923294085832561514768134430054145680946732899801819959803872957507726066628765568106339327418378363172928044273494557317720282206587699989138620247459473974711717385181144180680575211390079761735774371469639103051301629124116816471986044014593664088306366999283208888292707651802324574519626336995665574557155768537254602797490202858807359277619380513877290245691552419851416077,
      27803815294792815341165410290022171936344493718280571697273914903565715034662932878040043999737271047257782766165824273641839740453405651711028472803307534754906023543701167024501941922838775755706877853503369998603099385619441379548810955651551183542237640625482161843827307062092042536379590780873010196903489673229946573124150333607982065763900806097440779045319334442715218176613927879790187085876045333739207710075758086128284320,
      52316391653394087847456947753610722673605328744168367522673975099151440705871351791488413476936913130097964122017461736686161147458597652816496081650320009080015616631079172526181443764497955272900961739267557527674831534089638254570028078618184664224162925558108387224595465449647965797240497269990548346063759448445424792511403933327494409854569467408127829921519163421897789300421445,
      10597841944714795770884206428206716705271535186000773685778324313740445621583894734473691838569265251348139033336107101357462061255162144432154246417324630067895942298559899173130571091539349100166471010618919997720140031430808609867032562671049503136915601427351562239315612046991489614250787650094298750257512364319589372,
      18853478061495868318453008518161671140776726191715893520095002163718103977623066942945995970755694809963151138167587336652597034465969732910244740511220926235509748927854286572952493616177784427468087950667660574278298760958437565357734930407333050244804001728967985074435098,
      448291735095047158739959040944343744491774040618221790477882174774959128322213600142861799761829489387502137069885894698812816865444896157280574209678229429290255831667371223731340277897882371408690786410015703390472016559835625620816941522743736210862889644804241596218859116394252352963700085443531066196194581431791821484611084545,
      15565523559023434607703686972496862467638801479395542287140817809971034636308853391467992036000258680601566344631619877819807043339126815902286486164446654703513296571770326457088959839815529686060353270776119202325881727454727302509112868605974681977570005308616532094144535462009156904351235192571059171667274490926218238410389951858227237296830743689619935268125017041514911673127772859473157709465786967942325350704129,
      2360482345440295025593690573726467268105121422521160235438237417726768203665286642028455109186189586838511845362393718570239137206756297029519511989292156172234393644841427994372540226183694247039253904454660966305121387843928378614061795021919877851728151912272605328950299910957509148771567512577809528179882990629257019292823814767287693936342179289351912993208176890768531237665925838964365466436084569635594024000424253723414982811372960702993399862892513762238042355900603771626753965622538883679662377784584190306049,
      3282090877201055044774200479854053177775857323282797254128280920531841695531588085784130407121804786687782333497217217142752524278137630297338852086518795591243874529900669156629777756194499710057605049643234645933028315435203539058543353662594438926093656506878008684603781510640356509118224111910013802980389265266186797931423820729507847304708275224302384588188204735562139439880519080658370348521487198198585226129040665371459851375805000931014236817667904359387749663212079290282829564806875949287885921989629157888062230435745449747345311964753131329033943766707266111865071870308100198554738617119932844069082813049316107532631380339201,
      19968213873853009334995056753282416785630557740985791445593349634098026419664648567371322367278090224962771445154359418460130408452970830056254561847437504006479470605413345485613833365761681286532324024107185809941519196404127543370314076826770180870600443794854225475855232255603904388221205493661848289036178262369609856365814659474106981211258059113637953010652228674461470473201250982141298135383137733631683318486057457763094111208284371983727363313757196702627940823182205951008969408174321191847741489521870222126356409025014299853624909697320708280207188908295888866815534873089606629585822063315452311404026343058088490819342624695440710027041947395950280724174326921923361067748514034406685309188521626070617677815857489954589499110615832645705483170195332548013313] =
      some (148,136,682,64,564,564,0) := by
  decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
theorem tab_check_5 :
    tabScan 5 2007407628321175305532033095018101800338008968906469604770688020446763113506168939810908013486964763755596944824174712511388855006040305148370571223010434218130775423878365192280833852074886679737230770237211493680269410105657426032923525925592372069770299954960095518140003534816828540260372152491537943555579126742693475034801132469067592615447052052353000814753305362417441212512050650280418118321588428717824353161563961674800712507554641080732593404242509782460159048238541810612145129325971786076971433255924635238005970234542728562832785545569533022873156809776629211578348333843157908740905838807429792895828903500864476955860856349643371569628470742143846101960369355468736627663
      (tabKeys 5) [31593687500567994092874322822562314197009406745627553721264503058442,
      867052973318874035187722706605226976068671520780,
      159943042971622065380962023596781762887039901474498213358399298773023,
      228800358254845941089507311851016902343161260027485999063167025,
      24682568359818121323858967625443548514031566599064184867720933394,
      55821214025902701742023799894331044516156806042301421499434659536782852038657457776903259001043245832485132251562401894908215953694074900544,
      18156444455298611856934078967565026901856137066866464131423594660978291461515589459826780473592228258886764942300500242540,
      42365037062363437939142044127493941113558630358549308446892515878747824651054546146882082416222083799490330981404400480416,
      2481983285625028139896930654676916067311384515535996423213845951357625650095905532297856986548349841432,
      918540620748252330698903123261658498532421587292175575344504399361562380591208108024254325172959662543546811361620852027584485263335561194349625511272849646022962063312908416951758405142727948154617009049709,
      10024893935205026895482226278559626126791515441342836546053151094900929750185656624539692564485694352278358978645505825455452785440245201133258210679913019997646478296576985105434212060133830467775,
      411506198095217138253445687532887561713949455100539477015901633192866594894148863010901193815357196870115365330367480376012675217335471049172610966957041825957251239394162055456864164835146827337843555816485155,
      823012396190434340666211983595228532817161778742229021570017023234029808941131879287715304609269127283723070710353809127049128778105101020828569339495034903448852670334807544546666967903509295182358636825735577,
      555102467019560754125870167020729534974533796714451110691061821278520004229005635160256302319389613462599770343199086885618456584161350394267631788672414664707274305143695355934,
      24939122843156688037219813381207809542770670679410614109140974350720908468701472068552203532592054683160164612416686177306642260515842612374927926697585295050301030583342526393649434286745012142539094411692202454242567835478275668445361252983598802273852035140238405889949253816820277160662012097399873525299376672451840046310075072345896770069347441185165478,
      2076599129582081503762535962386928946106970129770444901139854180702750619358141993481170257010737368254577229596471381847233626593194334445458559601273272511008760396601105063390731287343333644141420677864389305086238551669898086881674599872810523209224852317910529014969209273858682613044091911128798182547540010833663596650689735950606836010,
      13506998186587639304053475068828430598775841445712870357046086672861609100457515615268549945697466993604713762344948062499893140331658486433639377635054134572253058135486387369467399157180820508932346078932821718888653538703993588016614592450928146615323655973825437949160179536406825172305475456175505121295505949763390098929269168760511952021769164726752346127054358223180719416713678,
      170482285060641447339174368798373708750763348831655420152668041880328054871724330635884558178819161803047297110120798238429026311763250931985841874212469362257361731474993318739151344210782536653679859743304146419191811225893256382635354441094722781647834715999766223354186609773708557242656489358716987683339558973121454142038782201959264837907896491881106,
      306868113109154614468328680888530311356055267720633478299215337698384136500813884311150756484860388900480170335758538927555884435131846166283879254089957760629963677200915323019180411903571395466398913114417066004797269934245033469579475554194465430084864777540210735475897567711326412607613986836173992271554569907758285806476857455232602865389687321981814,
      53873338319421773970758088687035325022171093427509324906291828266716411888329081620329880714895279957606105943056810808937992004561075254390403298112578471095044472024450746699446623324582685002521982314451221718298010336471652581106790093217214500,
      2307736581072174794814759910933947282713634775800907541700651029217277822344726615013105322106253477186953479560444911289060267990696516137680722139253632020776046159409857237579046341552481516286332197744702631951977041553198219096776843514138689904873525163613050957783662229585225415661645996426135331678733808861549080880485515431693472506823805302377433146027808641937363559672091725530398638426829040835157679240972985761844216322603996999780256155091201766073836351191144021423282292667113039761643,
      907438947462876314638651951248833253030565777610292661625324179435413657910708002994728008075956853362173428108126496693002830522512270361593873411571061536193108899388180502139280828061574920364717005046970536226005746678126664938662470256046493639258446070418352366635106728459141255622688321391151102918601740762468265261136558848718453133213800361636289236570554068332166496733672998315579246802302259788139378027247854848262234495050793361128492752177520487496850121543294625196104698802719732320027582893,
      32135348707841960317127544420831640037042896350282051062593904424732860086786917031897721175675759204285534593094963541466940008130381248829446140144834251689241854817479353322875823727884445688765884093692050199692958565130488436461218657794107692622752848880791094599363219932956979830435124960246589700123432046340793667580358220634889011073040752692058736413899878130920202161887871206687678099751513350263807370259289747118325561963828579441081215383548269577876439892227718649308819222124742039896603687311218660455417068037910374996104874530970490830606845321989914833447228434964325025,
      1130662066141078168366329629063274211487969430589562600421868991802119797117286209831745334740796038190795974804727256621101186130892589878027834812613991707714079093672342383603050381777711858340023389255985000344715478328765591640636711937897286691956074113219110037156208784993723392570883036883570822834373424545085236418746998172182863452140989717727766719036887082599868025651636329302048754554964019148421820506076004522050515010736448568265229309348082273429862144002200929190305217477716642669594355274474905109515757481269308442035348837207763576384472884964055537277809783085166694043362241323975,
      225951670602013791744455772104584415853855574996133617740711090446568674424824333883469911271251981053584661251669666138300312624839616867176386480281045907329526891254731208642816585977698123601467209602077221146836694609187813019762762208410454831149899369376225921907214925162652697400730693374241227591211921094445711974041494901728232855085835992004187526517487257704441991039036972613236679161544447964260161221623278500219662361793605975548267182146455266653000599328301205485192323930334516766384430632673573991747582121791155496097738742698389802445297936433409227240304142477210911,
      2376592525430726448122901639215063466409248090322426677056297493525852743095079822416765070904955326682544379579553034529774288949754593535582970811969761331300741474170349755557294289420795158159688821187768130750341332302231896274030289573410678496557176121062606342703831341217073455625164541955719359045330155333221870812089164012867169311329950529082609811323820015114001802624252700601869504101806501718627446782216109675655512337677580569633912911687836899101742290640701333380277517228324342451652373160282913426361031097573386750245860106627154530596521,
      1979148385197230406120827517917575380263976651730964261902972656625784590622775181438430120762236550865745602567034002531065845272890764552796870329750548859334800447760713848580865958127124826218532977654501617495406416243771948557183110232142054013947106594313163341024845569809647210429707327362070739835091371552508974682116407287502466646020582263673826026123136882725493026858,
      707733221470523712406294993345075602056264335838816065545658415149490462727380732965842538255551069203833191710596739331324217558339274096099631496209577963787906581216513900667427830951942693053995033592182332691953689511574091635540332439044027350801501226220084307563713464826633112801994680182543905638655618625851579099362043173252085343974499098236959958722587057893923965359240471711179189756974923019650325242311576445233121564306291124148466246460453157593627009924594071528069778336585400186474135493977676010232150390057635887006530928245725419438329979130463996772902940953219335892443900832879703164960624573847611598898968679401499672334060489347072976217012268752713908093168518625056401680923448344770461812599087105092714261770396985990595878128819650440826853440037827050026444346348159540433212,
      25557086322519844420131346929823442333326678705611658828401344703915227801763924152313348502378084709955701554987059251208510709565692087062532332973184523212265600812396942628879088742440327898759488121545791207440602856814142712155991154619051871832573011060693217689396185403580606299693644005643486298300610760176838864388271297046444676279691734033476426447187664959176266817757897007296235505730630392523663750285614358609899983410271584730554363715536089251701627061767983684062824192855475793633023333862715217779608168061275447759871471878448530853798820994124709430178618204764270851834546771292648282050753277243923613844731580799781432605580654584823499962095517299731582982400756246688958313956708647816288221459254626617014344387871405540343740744973629970327052872,
      44383969326288619856838018139556531431630278921369238357673853058797169068677039191742526700997664583824350630531875129484681546140214749474961260253828612875000524827410747067998045424866573996333650346198172040233105373131974218282171252564495195705019149448378045665219725468641205806305942357350933939279172899433606585583905261042843425387691261320676168640535381290510674759890182012183261829085150415445657226756280192006645264875885861671069806648121988266071993533471626811217791399797827776088903214322479391671989183428767923590004052695431352367792782370726803960002054879518993225416595718918413785467347904750009841125083072853068359526113371938616196313687824242206633224480410943740063851049969069258391898821989004603751616981363027594510751439293630359368070986344241130998755763568633359008313419990226320683547448846655849135331116703965898824783936415591827222738678824586038718646772591250154396,
      483298628342266312229506647597895056059889312786018589058408643297885812794739592523014806399932155059449006684610939619555157068181773768716171029769678453201484823497873317824171049466655487414280114253456699011286987790798176988823387194556166549906221615845450894929841303112030479355253891819844778437988882036533622881892418254442743189993458140257775215781139776806146336148956425035496960964467314882884657051824496731447247101445617350216306217420970092889994237561057991929643382274280166399936741672656470181866433185437304828541235370458834109281179377852701694686406627842920908764754859637192452280610650349997296460854600520223129822640402590443699336097938059052344305388540525044803173683386112916107855876865800167821857956739685023277552894666955727158367037602067891641361039983359268446137087166488186396813434728460591309701876963441153512122910293520094107017988136955117206205597346917249455216906797116157425317257431247138246141240,
      15304102892654782650992523471617823299412933174587204993312820828079516785082438981087067879888477873298902022960710830093890148839753942112207416511619486896416189107504909437873644612049079579097378398544930489077138954024898276278399988793147974170570509104461133481638642917252243376290312167008966355049021692126565674890747312470626547424432824458761220625008732272923388459418340297844708470117814958624324342835989229311438391840109335989805163702707846295944445760715436709967698222334483716489590313264263357337486500299633400002285618400217473361645330126031011195034559288806476481690176010662681254738270621629835853411679742831966936281053484270252309764734508420251631999749878476814313882446391818094457890275624547905890140387483402918909027206735976439901469315216618450085029587616086872092358016541927758059507330383544902274389352346182152392498260883311654033250494565302533193174136941172822977035701031100762894371711441705768661462434134655018780,
      1015868438559462459302309862935348594072689235885894868212258568364733979889275148693557586371076207197499252474785024473581648272468040839276466762649781543509740674430495160292916980436433929452607233013412177431526223007568034670452324299287493583299777130724701116468104559277487499022502407581567954304522501896038410230678709252962298763956161154980126967555472950964687751468287719449622773763784396312511275768629276656872918838955603998349857278777947034417007715696475959913628604644096042249030693192474440867038601100067869677474038315078692069911350530579245974812862040321428972816654218667965007774135872440885539138476583121624060626335758196890452541514008783118669247153086923061917088906313289300924557678771508787901439516136050500400210116174289505010576528915164135778224966546738934517697680009617205539745980564174977502258735903374939980960185230627601294819810453809997943272219413363016,
      10074477550059665283677764503472812207698769771361891048540917677660854434903428094545931868604166694333689382869635566967951981714477676047562464070833395438675718244225956920238589502212016988623380695856206048403363395625370306514759531656115503517287349925980899049437410504038680419991643032460953878438998336643965773777615333156660529427840653025503512515425807191490732103966083103021222024969551985129577226418525306419909955897783302623504185573627836224433579431590210237112048281711080059502463615275848631067454082878394347405186500599071462081056416585025320841722034799898371514653914841564857695599448024617980699931122140438558785576006591141144225517448977692467549336245052033785947635830207316269093608036795125075315399244140492281202355591328066790381738943162362117961283463136844044940499050794118091776122263387244546252720973803966879010890937428785778457532,
      495856796529469240827810391732068275587996190702720557461956898045593338909001934092686137407987440397420045952473824437618254109771359144591206764474652518514271276303568935433702226320869170705140074169962419293206905901717769585608069575642285974064237617306423839874,
      1342624101358623738836395865224252905451824674578360432166380873781704886873503917145334301378968517347339714010063769339882406155242870004197823286058771342183878593042335901451448268733953391346218720164450586111057329249148221313446236978370529989998934448669971791217860680667950368800922815129028233368737656861417750100461925278088750052612054083950899432076681305813337503205682089168011522] =
      some (58,69,351,34,175,120,0) := by
  decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
theorem tab_check_6 :
    tabScan 6 5742889764782139792376581157113469530345093968352792875659946513791839069115858444658035163520201451252707580124694758413814838391532828357478288637346009219789520482574821304142286534796108897776284134124041174031901017434522472262038947480191408500781129790771139720167784766719211030722223283528216114243001036526030972692342232771364641769555061357218669810136034459673432145443847966899777522749639875791273026672358877629419819623400319930920618440678936265142403190705655376227965109329339202093294632719055690710949217044646505259513210682898330400001851272142694641788527200967883147008692508502077129829631768284099179775733474109759553570092192678410931968512241280525240218503705808593804591486734811688628134130851524514720963688834398452308781399140024873853111405956500347267858425415133095586985019623958271879395208061069805440298165732179511960957746452284804977103560992370610001590232186334043302939305599765761752618916001458308495149111191816924307561868240582978145781269045158632433316367085339406043832087321185092493987397187216828546897268141923394142679924016817245533576509884859119784658492359489050024223479641440049173909530414210414980138945080313159508196988088396606781667509054491287656617661916065267406776546558329387339016931868176539011171198028869975030862112639542661987822834031387568788037130044014329741183053150178340623882614124966188060492457718250209659056399554480400258857868101597779539228379438543272149743910481653499125609411804409213089313176405124580622802861028687150777504764439269926355326784379031999236376092603164033123274810504226958148556577663592617965076863729639305347118291624372116820113883756688228145015800941779378912102069368630998431625433363089726876694419564347591731425567137698429279280348112592756053216112581180970324664583157388466586442176813481063669499262990994150281737401941889065603347359024886678804
      (tabKeys 6) [15606953519739679574595475649153764571986018869278,
      3454769728187021095711426276605847996376295750453155717011855093612624,
      1547736838227785772702782567805549398058239358436725611941755450886189189,
      592381640635634249712372509129289077536811631696978124745770946620,
      4837848643104057954178628912058067360655331461410972532878187228983287795140986138145253903046703206166716,
      11800209520194453313021364677168057450824896991012287876696934161500036003995025835985050191074235045947479043500220328634277130651394139814366777741,
      31467225387185210221058484634033252228663490856792328158240644090990954847216677969411271946854156889282373984829370428356238690426978603790777184810,
      146666590296083004258454223737737158844002988273154728184968034079692280650045084428503790737571924,
      30796474168949819518418650442059696641998158576247790243709445350188096606271400184259630484740148026717882583212401143378618619556924897887207150278135610588989572161133545215143030939220466242740568,
      1290500841281835572771197409208276055172905839059605264610316205438884994065094206110364458676611616916994625337610362448571532020118549765423532449140664827892936748390617973835148370488897823213779506037942615902441995875281592038685856406636868371321,
      4362411109455877043141608329892642865226985429990730461133874019068738094539553449743553805649209027421306299770146334596683224718266885371879051437682103726583652937081852004331264418711051655113076471726453599828019453324347703815812340494440264685294433579740645422855993095070983,
      112072341430903449458119092846161041733049646291441286274017314244053738915076648698507083243910822851306388124228078661607555100139702929760290298731938960309668633325164108843522315652257930028327424382251019809528832427298504536504101938714401181011272672362615948751984026471706596563778599883206228489974387928314321607063243,
      42193128134027860258437011363979128038123169763298044010369539,
      39732633050966479084451250292649739153870158621140806488544713561149191338947023282477906436922333478293350772878970883,
      789501988931480825967442635310619112418069495231802845869056100347816033897109330561020590136234711432049710507262130104175214674757823288925481636265826978402719136798102391274030164191743896186922499,
      2526335344890015812962122329505818563366755394536587887671709882396029427995793906058562544952233356155897692921363683250207262222169885600855905003850639953382377537894164941035999582996474321992010010105935157296288480207871173358657999346002374360288419384271626018995987066410574894503772540261614997746724725408698898502659,
      5698173076613227674810677771193069257222165416002015762245283971575580972021711747777545390390371584654342067302038523610620873368296834188098998947332828416220987740973547153208162881237414258871512622029301486001583408806253776299910085471608104143291357763423863241260217933933442026897494750593794811341734294640150855762064629848348950919546418165335632386455485359775239594309914483328787547687380632153236403720071907256175957089025815403989218692954695949884362995207693670230221385973031642263405697539] =
      some (7,8,29,12,202,86,31) := by
  decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
theorem tab_check_7 :
    tabScan 7 282223101441734817344096563612733121384387923275812081790280406165362563085361765707183761464595114577685013553563807735147739080079837598239679549375683154071671469552190814524116367594298388764494475118750012816570466687771941437698890584836165810731436244825087775006064536809988090261178307437829233251575052206032644461574447512579395773711208563207883573271258098191597912524824520881937135571631766660151062617843940366629075759602400507245745857751061613654629977828717429131231744380975225187119646591595318261737567862714877876685104047199442782152818306390624121786788936465819613956342374011875481396186467392134796791167187524473784144488888833883656696227765186909352736827566101649736796824624719587240676428623050512224933980579002699166105059002944683049696897968673458664946248573431651885406572444267031626355968708096615290624007034273651850343405112955673958077805208385945011039547751216512175469885282677586353955136182642042889016979869945151514741104182549493791921959628801785690897396377491848380736555905739740885912653816124278865410417391320487533353998460962371876567161368574502882836111220074809369544060624484458802627870855945251072229241877488617058565714695263774255122102077491806632138366497349533465931304935871684304066352617176040782692509754008318247227750429538352745674167663690041561816222041634436902222751429150165534934347674290017768119231482970206569840696038337330912027088146200222260210127253867405148296729913955032036692760288161705278989710264706550411004343918610780586
      (tabKeys 7) [26880,
      161065552385,
      1367181108081648312947715,
      94828814864615711894406310905392441886481998191777830407,
      48382567244695902172365558373219299317906226422474974541871853658370503121327905446705474594872668109312007,
      1765914892385970699739601051520237669478870850626788775226729278217292092244629513031664644950796322037596931702470331730793146975364883156363019177380982461156567559299948552462821413500207317511] =
      some (0,0,0,0,64,6,6) := by
  decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
theorem tab_check_8 :
    tabScan 8 21148298913510986337825339442874959823828219344243771180196034300619533191283111257232270177151101423546242726114898901630660291220775094614588763065756444396368595799377503289983351518623039804995893596556089552086643406510879852946254929066092689355872895
      (tabKeys 8) [268800,
      2668397310170070017,
      43927217333845836573689165023987146756] =
      some (0,0,0,0,10,0,0) := by
  decide +kernel
theorem tab_totals :
    [(53,41,95,55,102,102,0),(148,136,682,64,564,564,0),(58,69,351,34,175,120,0),(7,8,29,12,202,86,31),(0,0,0,0,64,6,6),(0,0,0,0,10,0,0)].foldl tabPlus (0,0,0,0,0,0,0) =
      (266,254,1157,165,1117,878,37) ∧ 266+254+1157 = 1677 := by
  decide +kernel
theorem tab_separated :
    [(3,3,0,1),(6,3,1,3),(9,3,2,6),(4,4,0,7),(8,4,1,32),(12,4,2,86),(5,5,0,21),(10,5,1,140),(15,5,2,500),(6,6,0,51),(12,6,1,432)].all (fun (n,r,s,u) => n == r*(s+1) && tabA r s == u) = true := by
  decide +kernel
def tabBlocks (k : Nat) :=
  (List.range 32).filter fun m => ((List.range 5).filter (fun i => m.testBit i)).length == k
def tabInter (k h : Nat) :=
  (tabBlocks k).flatMap fun a =>
    ((tabBlocks k).filter (fun b => a < b && (a &&& b) ∈ tabBlocks h)).map (a,·)
theorem tab_example :
    (tabBlocks 3).length = 10 ∧ (tabInter 3 2).length = 30 ∧
    (tabInter 3 1).length = 15 ∧ (tabInter 2 0).length = 15 ∧
    let base := (tabFac 6 : Int)+(tabBlocks 3).length*
      (6*(tabFac 2:Int)*tabFac 3-(tabFac 3:Int)*tabFac 4)
    let pair := (tabInter 3 2).length * tabFac 2 * tabFac 3 +
      (tabInter 3 1).length * tabFac 2 ^ 3
    let last := -(tabFac 2:Int)*(tabInter 2 0).length*tabFac 2
    base = 0 ∧ pair = 480 ∧ last = -60 ∧ base+pair+last = 420 := by
  decide +kernel
end Circle
namespace Circle
def bitOnes (w : Nat) : Nat := (1 <<< w) - 1
def bitBand (w lo hi : Nat) : Nat := bitOnes (w * hi) ^^^ bitOnes (w * lo)
def bitPeriod (n w y b : Nat) : Nat :=
  if b ≤ y+1 then bitBand w (y+1-b) (y+1)
  else bitOnes (w * (y+1)) ||| bitBand w (n+y+1-b) n
def bitHits (n N w y b : Nat) : Nat :=
  bitPeriod n w y b * (bitOnes N / bitOnes (w*n))
def bitState (n N y : Nat) : List Nat → Nat × Nat
  | [] => (0,0)
  | b::bs =>
    let m := bitHits n N (n^bs.length) y b
    let p := bitState n N y bs
    (m ||| p.1, (m &&& p.1) ||| p.2)
def bitAcross (n N a : Nat) (ls : List Nat) : Nat → Nat
  | 0 => bitOnes N
  | y+1 =>
    let p := bitState n N y ls
    bitAcross n N a ls y &&& (if y < a then p.1 else p.2)
def bitSuccess (n a : Nat) (ls : List Nat) : Nat := bitAcross n (n^ls.length) a ls n
theorem bitSuccess_lt (n a : Nat) (ls : List Nat) : bitSuccess n a ls < 2^(n^ls.length) := by
  have h (s : Nat) : bitAcross n (n^ls.length) a ls s < 2^(n^ls.length) := by
    induction s with
    | zero =>
      rw [bitAcross,bitOnes,Nat.one_shiftLeft]
      have := Nat.two_pow_pos (n^ls.length)
      omega
    | succ y ih =>
      rw [bitAcross]
      exact Nat.lt_of_le_of_lt Nat.and_le_left ih
  exact h n
theorem ones_testBit (w j : Nat) : (bitOnes w).testBit j = true ↔ j<w := by
  simp only [bitOnes,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
theorem band_testBit (w lo hi j : Nat) (hw : 0<w) (h : lo ≤ hi) :
    (bitBand w lo hi).testBit j = true ↔ lo ≤ j/w ∧ j/w < hi := by
  rw [bitBand,Nat.testBit_xor]
  by_cases e : j/w < lo
  · have e₁ : j<w*lo := Nat.mul_comm lo w ▸ (Nat.div_lt_iff_lt_mul hw).mp e
    have e₂ := Nat.lt_of_lt_of_le e₁ (Nat.mul_le_mul_left w h)
    rw [(ones_testBit _ _).mpr e₁,(ones_testBit _ _).mpr e₂]
    simp [Nat.not_le.mpr e]
  · have z : (bitOnes (w*lo)).testBit j = false := by
      have t : w*lo ≤ j := by
        rw [Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le hw).mp (Nat.le_of_not_gt e)
      simp [bitOnes,Nat.one_shiftLeft,Nat.not_lt.mpr t]
    rw [z,Bool.xor_false,ones_testBit,Nat.div_lt_iff_lt_mul hw,Nat.mul_comm hi]
    simp [Nat.le_of_not_gt e]
theorem ones_stepBit (p k : Nat) :
    bitOnes (p*(k+1)) = 2^p * bitOnes (p*k) + bitOnes p := by
  simp only [bitOnes,Nat.one_shiftLeft,Nat.mul_succ,Nat.pow_add,Nat.mul_sub]
  rw [Nat.mul_comm (2^(p*k)) (2^p)]
  have := Nat.le_mul_of_pos_right (2^p) (Nat.two_pow_pos (p*k))
  have := Nat.two_pow_pos p
  omega
theorem ones_dvdBit (p k : Nat) : bitOnes p ∣ bitOnes (p*k) := by
  induction k with
  | zero => simp [bitOnes]
  | succ k ih =>
    rw [ones_stepBit]
    exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd ih _) (Nat.dvd_refl _)
theorem repeat_stepBit (p k : Nat) (hp : 0<p) :
    bitOnes (p*(k+1)) / bitOnes p = 2^p * (bitOnes (p*k) / bitOnes p) + 1 := by
  have d : 0 < bitOnes p := by
    have := Nat.pow_lt_pow_right (show 1<2 by decide) hp
    rw [Nat.pow_zero] at this
    rw [bitOnes,Nat.one_shiftLeft]
    omega
  apply Nat.div_eq_of_eq_mul_left d
  rw [ones_stepBit,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.div_mul_cancel (ones_dvdBit p k)]
theorem repeat_testBit (p k a : Nat) (hp : 0<p) (ha : a<2^p) (j : Nat) (hj : j<p*k) :
    (a * (bitOnes (p*k) / bitOnes p)).testBit j = a.testBit (j%p) := by
  induction k generalizing j with
  | zero => simp at hj
  | succ k ih =>
    rw [repeat_stepBit p k hp,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm a,
      Nat.testBit_two_pow_mul_add _ ha]
    split
    · rename_i h
      rw [Nat.mod_eq_of_lt h]
    · rename_i h
      rw [Nat.mul_succ] at hj
      rw [ih (j-p) (by omega),← Nat.mod_eq_sub_mod (show j≥p by omega)]
def distBit (n x y : Nat) := if x ≤ y then y-x else n+y-x
theorem period_testBit (n w y b j : Nat) (hw : 0<w) (hy : y<n) (hb : b≤n) :
    (bitPeriod n w y b).testBit j = true ↔ j/w<n ∧ distBit n (j/w) y < b := by
  rw [bitPeriod,distBit]
  split
  · rw [band_testBit _ _ _ _ hw (by omega)]
    split <;> omega
  · rw [Nat.testBit_or,Bool.or_eq_true,ones_testBit,
      band_testBit _ _ _ _ hw (by omega),Nat.mul_comm w (y+1),
      ← Nat.div_lt_iff_lt_mul hw]
    generalize j/w = x
    split <;> omega
theorem period_ltBit (n w y b : Nat) (hw : 0<w) (hy : y<n) (hb : b≤n) :
    bitPeriod n w y b < 2^(w*n) := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  have h : n ≤ j/w := (Nat.le_div_iff_mul_le hw).mpr (by rwa [Nat.mul_comm])
  apply Bool.eq_false_iff.mpr
  intro t
  exact Nat.not_lt.mpr h ((period_testBit n w y b j hw hy hb).mp t).1
theorem hits_testBit (n N w y b j : Nat) (hw : 0<w) (hy : y<n) (hb : b≤n)
    (d : w*n ∣ N) (hj : j<N) :
    (bitHits n N w y b).testBit j = true ↔ distBit n (j/w%n) y < b := by
  obtain ⟨k,rfl⟩ := d
  rw [bitHits,repeat_testBit (w*n) k _ (Nat.mul_pos hw (by omega)) (period_ltBit n w y b hw hy hb) j hj,
    period_testBit n w y b _ hw hy hb,Nat.mod_mul_right_div_self,and_iff_right (Nat.mod_lt _ (by omega))]
variable {n : Nat} [NeZero n]
theorem one_hitBit (x y : Fin n) (i : Nat) (hi : i<n) :
    x + Fin.ofNat n i = y ↔ distBit n x.val y.val = i := by
  rw [Fin.ext_iff,Fin.val_add,Fin.val_ofNat,Nat.add_mod_mod,distBit]
  by_cases u : x.val+i < n
  · rw [Nat.mod_eq_of_lt u]
    split <;> omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    split <;> omega
theorem arc_distBit (x y : Fin n) (b : Nat) (hb : b≤n) :
    arc x b y = if distBit n x.val y.val < b then 1 else 0 := by
  induction b with
  | zero => simp [arc]
  | succ b ih =>
    simp only [arc,ih (by omega),hit,one_hitBit x y b (by omega)]
    split <;> split <;> split <;> omega
theorem arc_boundsBit (x y : Fin n) (b : Nat) (hb : b≤n) :
    0 ≤ arc x b y ∧ arc x b y ≤ 1 := by
  rw [arc_distBit _ _ _ hb]
  split <;> omega
theorem arc_hitBit (N w y b j : Nat) (hw : 0<w) (hy : y<n) (hb : b≤n)
    (d : w*n ∣ N) (hj : j<N) :
    (bitHits n N w y b).testBit j = true ↔
      1 ≤ arc (Fin.ofNat n (j/w)) b (Fin.ofNat n y) := by
  rw [hits_testBit n N w y b j hw hy hb d hj,arc_distBit _ _ _ hb,
    Fin.val_ofNat,Fin.val_ofNat,Nat.mod_eq_of_lt hy]
  split <;> omega
def freeBit (j : Nat) : List Nat → Profile n
  | [] => fun _ => 0
  | b::bs => fun v => arc (Fin.ofNat n (j/n^bs.length)) b v + freeBit j bs v
theorem free_nonnegBit (j : Nat) (ls : List Nat) (h : ∀ b∈ls, b≤n) (v : Fin n) :
    0 ≤ freeBit j ls v := by
  induction ls with
  | nil => exact Int.le_refl _
  | cons b bs ih =>
    rw [freeBit]
    exact Int.add_nonneg (arc_boundsBit _ _ b (h b List.mem_cons_self)).1
      (ih fun c hc => h c (List.mem_cons_of_mem _ hc))
theorem state_testBit (N y : Nat) (ls : List Nat) (j : Nat) (h : ∀ b∈ls, b≤n)
    (hy : y<n) (d : n^ls.length ∣ N) (hj : j<N) :
    ((bitState n N y ls).1.testBit j = true ↔ 1 ≤ freeBit j ls (Fin.ofNat n y)) ∧
    ((bitState n N y ls).2.testBit j = true ↔ 2 ≤ freeBit j ls (Fin.ofNat n y)) := by
  induction ls with
  | nil => simp [bitState,freeBit]
  | cons b bs ih =>
    have ht : ∀ c∈bs, c≤n := fun c hc => h c (List.mem_cons_of_mem _ hc)
    have hb := h b List.mem_cons_self
    have d' := Nat.dvd_trans (Nat.pow_dvd_pow n (show bs.length ≤ (b::bs).length by simp)) d
    obtain ⟨seen,twice⟩ := ih ht d'
    rw [List.length_cons,Nat.pow_succ] at d
    have hw : 0<n^bs.length := Nat.pow_pos (by omega)
    have he := arc_hitBit _ _ _ _ _ hw hy hb d hj
    have u := arc_boundsBit (Fin.ofNat n (j/n^bs.length)) (Fin.ofNat n y) b hb
    have t := free_nonnegBit j bs ht (Fin.ofNat n y)
    simp only [bitState,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,
      he,seen,twice,freeBit]
    omega
theorem anchor_testBit (a y : Nat) (ha : a≤n) (hy : y<n) :
    arc (0 : Fin n) a (Fin.ofNat n y) = if y<a then 1 else 0 := by
  rw [arc_distBit _ _ _ ha,Fin.val_ofNat,Nat.mod_eq_of_lt hy]
  simp [distBit]
theorem across_testBit (a : Nat) (ls : List Nat) (j t : Nat) (ha : a≤n) (h : ∀ b∈ls, b≤n)
    (hj : j<n^ls.length) (ht : t≤n) :
    (bitAcross n (n^ls.length) a ls t).testBit j = true ↔
      ∀ y, y<t → 2 ≤ arc (0 : Fin n) a (Fin.ofNat n y) + freeBit j ls (Fin.ofNat n y) := by
  induction t with
  | zero => simp [bitAcross,ones_testBit,hj]
  | succ t ih =>
    have hy : t<n := by omega
    have u := state_testBit _ t ls j h hy (Nat.dvd_refl _) hj
    have v :
        (if t<a then (bitState n (n^ls.length) t ls).1 else (bitState n (n^ls.length) t ls).2).testBit j = true ↔
        2 ≤ arc (0 : Fin n) a (Fin.ofNat n t) + freeBit j ls (Fin.ofNat n t) := by
      rw [anchor_testBit a t ha hy]
      split
      · rw [u.1]
        omega
      · rw [u.2]
        omega
    simp only [bitAcross,Nat.testBit_and,Bool.and_eq_true,ih (by omega),v]
    constructor
    · rintro ⟨p,q⟩ y ey
      by_cases e : y=t
      · exact e.symm ▸ q
      · exact p y (by omega)
    · intro p
      exact ⟨fun y ey => p y (by omega),p t (by omega)⟩
theorem bitSuccess_iff (a : Nat) (ls : List Nat) (j : Nat) (ha : a≤n) (h : ∀ b∈ls, b≤n)
    (hj : j<n^ls.length) :
    (bitSuccess n a ls).testBit j = true ↔
      ∀ v, 2 ≤ arc (0 : Fin n) a v + freeBit j ls v := by
  rw [bitSuccess,across_testBit a ls j n ha h hj (Nat.le_refl _)]
  constructor
  · intro p v
    have z : Fin.ofNat n v.val = v := Fin.ext (by rw [Fin.val_ofNat,Nat.mod_eq_of_lt v.isLt])
    exact z ▸ p v.val v.isLt
  · exact fun p y _ => p (Fin.ofNat n y)
theorem free_modBit (j : Nat) (ls : List Nat) (v : Fin n) :
    freeBit (j % n^ls.length) ls v = freeBit j ls v := by
  induction ls generalizing j with
  | nil => rfl
  | cons b bs ih =>
    have d := Nat.pow_dvd_pow n (show bs.length ≤ (b::bs).length by simp)
    have u : freeBit (j % n^(b::bs).length) bs v = freeBit j bs v := by
      rw [← ih (j % n^(b::bs).length),Nat.mod_mod_of_dvd j d,ih]
    have e (i : Nat) : Fin.ofNat n (i%n) = Fin.ofNat n i :=
      Fin.ext (by rw [Fin.val_ofNat,Fin.val_ofNat,Nat.mod_mod])
    rw [List.length_cons,Nat.pow_succ] at u
    simp only [freeBit,u,List.length_cons,Nat.pow_succ,Nat.mod_mul_right_div_self,e]
theorem range_blocksBit (n w : Nat) (f : Nat → Int) :
    tot (List.range (w*n)) f =
      tot (List.range n) (fun x => tot (List.range w) (fun y => f (w*x+y))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,List.range_add,List.range_succ (n:=n)]
    simp only [tot,List.map_append,List.sum_append,List.map_map,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Int.add_zero,Function.comp_def] at ih ⊢
    rw [ih]
theorem site_listBit (n : Nat) [NeZero n] :
    (List.range n).map (Fin.ofNat n) = List.finRange n := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  have k : i < n := by simpa using hj
  apply Fin.ext
  simp [List.getElem_finRange,Fin.val_ofNat,Nat.mod_eq_of_lt k]
theorem tot_congrBit {A : Type} (l : List A) (f g : A → Int) (h : ∀ i∈l, f i = g i) :
    tot l f = tot l g := by
  exact congrArg List.sum (List.map_congr_left h)
theorem free_blockBit (x j b : Nat) (bs : List Nat) (hj : j<n^bs.length) (v : Fin n) :
    freeBit (n^bs.length*x+j) (b::bs) v = arc (Fin.ofNat n x) b v + freeBit j bs v := by
  have w : 0<n^bs.length := by omega
  have e := free_modBit (n^bs.length*x+j) bs v
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hj] at e
  simp only [freeBit,Nat.mul_add_div w,Nat.div_eq_of_lt hj,Nat.add_zero,e]
theorem placement_profileBit (ls : List Nat) (f : Profile n) :
    placements ls f =
      tot (List.range (n^ls.length)) (fun j => covered (fun v => f v + freeBit j ls v)) := by
  induction ls generalizing f with
  | nil => simp [placements,freeBit,show List.range 1 = [0] by rfl]
  | cons b bs ih =>
    rw [List.length_cons,Nat.pow_succ,range_blocksBit,placements,S,← site_listBit]
    have z (g : Fin n → Int) :
        tot ((List.range n).map (Fin.ofNat n)) g = tot (List.range n) (fun x => g (Fin.ofNat n x)) :=
      by simp only [tot,List.map_map,Function.comp_def]
    rw [z]
    apply tot_congrBit
    intro x _
    rw [ih]
    apply tot_congrBit
    intro j hj
    apply congrArg covered
    funext v
    rw [free_blockBit x j b bs (List.mem_range.mp hj),Int.add_assoc]
theorem bitSuccess_count (n : Nat) [NeZero n] (a : Nat) (ls : List Nat)
    (ha : a ≤ n) (hb : ∀ b ∈ ls, b ≤ n) :
    placements ls (arc (0 : Fin n) a) =
      tot (List.range (n^ls.length)) (fun j => if (bitSuccess n a ls).testBit j then 1 else 0) := by
  rw [placement_profileBit]
  apply tot_congrBit
  intro j hj
  rw [covered_spec]
  have h := bitSuccess_iff a ls j ha hb (List.mem_range.mp hj)
  split <;> split <;> simp_all
end Circle
namespace Circle
def bitColumn (k x : Nat) := (x &&& ((2^(16*k)-1)/65535)) % 65535
def bitPop (k x : Nat) := ((List.range 16).map fun i => bitColumn k (x >>> i)).sum
def bitTally (N x : Nat) : Int :=
  let k := (N+15)/16
  if k < 65535 then bitPop k x
  else tot (List.range N) (fun j => if x.testBit j then 1 else 0)
def bitResult (n : Nat) : List Nat → Int
  | [] => 0
  | a::ls => bitTally (n^ls.length) (bitSuccess n a ls)
def bitGroup (n r s : Nat) :=
  (tabLengths n r 1 (2*n+s)).map (bitResult n)
theorem bit_geometric (k : Nat) :
    2^(16*k) = 1+65535*((2^(16*k)-1)/65535) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.mul_succ, Nat.pow_add]
    have h : 2^(16*k) * 2^16 - 1 = 65535 * (1 + 65536*((2^(16*k)-1)/65535)) := by
      omega
    rw [h,Nat.mul_div_cancel_left _ (by decide)]
    omega
theorem bit_mask_next (k : Nat) :
    (2^(16*(k+1))-1)/65535 = 1 + 65536*((2^(16*k)-1)/65535) := by
  have hi := bit_geometric k
  rw [Nat.mul_succ, Nat.pow_add]
  have h : 2^(16*k) * 2^16 - 1 = 65535 * (1 + 65536*((2^(16*k)-1)/65535)) := by omega
  rw [h,Nat.mul_div_cancel_left _ (by decide)]
theorem bit_and_block (x y : Nat) :
    x &&& (1+65536*y) = (if x.testBit 0 then 1 else 0) + 65536*((x >>> 16) &&& y) := by
  have a : (x &&& (1+65536*y)) % 2^16 = x%2 := by
    rw [Nat.and_mod_two_pow,Nat.add_mul_mod_self_left]
    change x % (2^16) &&& (2^1-1) = x%2
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_mod_of_dvd _ (by decide : 2^1 ∣ 2^16)
  have b : (x &&& (1+65536*y)) / (2^16) = (x >>> 16) &&& y := by
    rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib]
    congr 1
    rw [Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (by decide)]
    exact Nat.zero_add y
  have h := Nat.mod_add_div (x &&& (1+65536*y)) (2^16)
  rw [a,b] at h
  rw [← h,Nat.testBit_zero]
  split <;> simp_all <;> omega
theorem bit_column_succ (k x : Nat) :
    bitColumn (k+1) x =
      ((if x.testBit 0 then 1 else 0) + bitColumn k (x >>> 16)) % 65535 := by
  unfold bitColumn
  rw [bit_mask_next,bit_and_block]
  generalize (x >>> 16) &&& ((2^(16*k)-1)/65535) = z
  have e : 65536*z = z + 65535*z := by omega
  rw [e,← Nat.add_assoc,Nat.add_mul_mod_self_left,Nat.add_mod_mod]
theorem bit_column_le (k x : Nat) : bitColumn k x ≤ k := by
  induction k generalizing x with
  | zero => simp [bitColumn]
  | succ k ih =>
    rw [bit_column_succ]
    apply Nat.le_trans (Nat.mod_le ..)
    have := ih (x >>> 16)
    split <;> omega
theorem bit_column_step (k x i : Nat) (h : k+1 < 65535) :
    bitColumn (k+1) (x >>> i) =
      (if x.testBit i then 1 else 0) + bitColumn k ((x >>> 16) >>> i) := by
  have t : (x >>> i) >>> 16 = (x >>> 16) >>> i := by
    apply Nat.eq_of_testBit_eq
    intro b
    simp only [Nat.testBit_shiftRight,Nat.add_left_comm]
  rw [bit_column_succ,t,Nat.testBit_shiftRight,Nat.add_zero]
  apply Nat.mod_eq_of_lt
  have := bit_column_le k ((x >>> 16) >>> i)
  split <;> omega
theorem bit_pop_step (k x : Nat) (h : k+1 < 65535) :
    (bitPop (k+1) x : Int) = tot (List.range 16) (fun i => if x.testBit i then 1 else 0) +
      (bitPop k (x >>> 16) : Int) := by
  unfold bitPop
  generalize List.range 16 = is
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,Int.natCast_add,tc]
    rw [ih,bit_column_step k x i h,Int.natCast_add]
    split <;> simp only [Int.natCast_zero,Int.natCast_one] <;> omega
theorem bit_pop_spec (k x : Nat) (h : k < 65535) :
    (bitPop k x : Int) = tot (List.range (16*k)) (fun i => if x.testBit i then 1 else 0) := by
  induction k generalizing x with
  | zero =>
    have h0 : ∀ i, bitColumn 0 (x >>> i) = 0 := by simp [bitColumn]
    simp [bitPop,h0]
    rfl
  | succ k ih =>
    rw [bit_pop_step k x h,ih _ (by omega),Nat.mul_succ,Nat.add_comm,List.range_add]
    simp only [tot,List.map_append,List.sum_append,List.map_map,Function.comp_def,Nat.testBit_shiftRight]
theorem bit_pad (N m x : Nat) (hx : x < 2^N) :
    tot (List.range (N+m)) (fun i => if x.testBit i then 1 else 0) =
      tot (List.range N) (fun i => if x.testBit i then 1 else 0) := by
  rw [List.range_add]
  simp only [tot,List.map_append,List.sum_append,List.map_map,Function.comp_def]
  have hi (i : Nat) : x.testBit (N+i) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
  have z (is : List Nat) : (is.map (fun _ => (0 : Int))).sum = 0 := by
    induction is <;> simp_all
  simp [hi,z]
theorem bit_tally_spec (N x : Nat) (hx : x < 2^N) :
    bitTally N x = tot (List.range N) (fun i => if x.testBit i then 1 else 0) := by
  unfold bitTally
  dsimp only
  split
  · rename_i h
    rw [bit_pop_spec _ _ h]
    have e : 16*((N+15)/16) = N + (16*((N+15)/16) - N) := by omega
    rw [e]
    exact bit_pad _ _ _ hx
  · rfl
theorem bit_result_correct (n : Nat) [NeZero n] (a : Nat) (ls : List Nat)
    (ha : a ≤ n) (hb : ∀ b ∈ ls, b ≤ n) :
    bitResult n (a::ls) = placements ls (arc (0 : Fin n) a) := by
  rw [bitResult,bit_tally_spec _ _ (bitSuccess_lt n a ls),bitSuccess_count n a ls ha hb]
theorem bit_bounded {n b : Nat} {xs : List Nat} (h : tabOrd n b xs) :
    ∀ x ∈ xs, x ≤ n := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | e
    · exact Nat.le_of_lt h.2.1
    · exact ih h.2.2 y e
def bitReference (n : Nat) [NeZero n] : List Nat → Int
  | [] => 0
  | a::ls => placements ls (arc (0 : Fin n) a)
def bitExact (n r s : Nat) [NeZero n] :=
  (tabLengths n r 1 (2*n+s)).map (bitReference n)
theorem bit_exact (n r s : Nat) [NeZero n] : bitExact n r s = bitGroup n r s := by
  apply List.map_congr_left
  intro xs h
  cases xs with
  | nil => rfl
  | cons a ls =>
    have p := ((tab_domain n r 1 _ (a::ls) (Nat.pos_of_ne_zero (NeZero.ne n))).mp h).2.2
    rw [bitReference,bit_result_correct n a ls (Nat.le_of_lt p.2.1) (bit_bounded p.2.2)]
theorem bit_lookup (n r s a : Nat) [NeZero n] (ls : List Nat)
    (hr : (a::ls).length = r) (hm : (a::ls).sum = 2*n+s) (ho : tabOrd n 1 (a::ls)) :
    (bitExact n r s)[(tabLengths n r 1 (2*n+s)).idxOf (a::ls)]? =
      some (placements ls (arc (0 : Fin n) a)) := by
  have he := (tab_domain n r 1 (2*n+s) (a::ls) (Nat.pos_of_ne_zero (NeZero.ne n))).mpr ⟨hr,hm,ho⟩
  have hi := List.idxOf_lt_length_iff.mpr he
  rw [bitExact,List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem_idxOf hi]
  rfl
def bitKeySizes (r : Nat) :=
  (tabKeys r).map fun (n,s) => (n,s,(tabLengths n r 1 (2*n+s)).length)
theorem bit_keys_3 : bitKeySizes 3 = [(3,0,1),(4,0,1),(4,1,1),(5,0,2),(5,1,1),(5,2,1),(6,0,3),(6,1,2),(6,2,1),(6,3,1),(7,0,4),(7,1,3),(7,2,2),(7,3,1),(7,4,1),(8,0,5),(8,1,4),(8,2,3),(8,3,2),(8,4,1),(8,5,1),(9,0,7),(9,1,5),(9,2,4),(9,3,3),(9,4,2),(9,5,1),(9,6,1),(10,0,8),(10,1,7),(10,2,5),(10,3,4),(10,4,3),(10,5,2),(10,6,1),(10,7,1),(11,0,10),(11,1,8),(11,2,7),(11,3,5),(11,4,4),(11,5,3),(11,6,2),(11,7,1),(11,8,1),(12,0,12),(12,1,10),(12,2,8),(12,3,7),(12,4,5),(12,5,4),(12,6,3),(12,7,2),(12,8,1),(12,9,1),(13,1,12),(14,1,14),(15,1,16),(16,1,19)] := by
  decide +kernel
theorem bit_cases_3_3_0 : bitExact 3 3 0 = [2] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_4_3_0 : bitExact 4 3 0 = [2] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_4_3_1 : bitExact 4 3 1 = [6] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_5_3_0 : bitExact 5 3 0 = [2,2] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_5_3_1 : bitExact 5 3 1 = [6] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_5_3_2 : bitExact 5 3 2 = [12] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_6_3_0 : bitExact 6 3 0 = [2,2,2] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_6_3_1 : bitExact 6 3 1 = [6,6] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_6_3_2 : bitExact 6 3 2 = [12] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_6_3_3 : bitExact 6 3 3 = [20] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_7_3_0 : bitExact 7 3 0 = [2,2,2,2] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_7_3_1 : bitExact 7 3 1 = [6,6,6] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_7_3_2 : bitExact 7 3 2 = [12,12] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_7_3_3 : bitExact 7 3 3 = [20] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_7_3_4 : bitExact 7 3 4 = [30] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_8_3_0 : bitExact 8 3 0 = [2,2,2,2,2] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_8_3_1 : bitExact 8 3 1 = [6,6,6,6] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_8_3_2 : bitExact 8 3 2 = [12,12,12] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_8_3_3 : bitExact 8 3 3 = [20,20] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_8_3_4 : bitExact 8 3 4 = [30] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_8_3_5 : bitExact 8 3 5 = [42] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_9_3_0 : bitExact 9 3 0 = [2,2,2,2,2,2,2] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_9_3_1 : bitExact 9 3 1 = [6,6,6,6,6] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_9_3_2 : bitExact 9 3 2 = [12,12,12,12] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_9_3_3 : bitExact 9 3 3 = [20,20,20] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_9_3_4 : bitExact 9 3 4 = [30,30] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_9_3_5 : bitExact 9 3 5 = [42] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_9_3_6 : bitExact 9 3 6 = [56] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_10_3_0 : bitExact 10 3 0 = [2,2,2,2,2,2,2,2] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_10_3_1 : bitExact 10 3 1 = [6,6,6,6,6,6,6] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_10_3_2 : bitExact 10 3 2 = [12,12,12,12,12] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_10_3_3 : bitExact 10 3 3 = [20,20,20,20] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_10_3_4 : bitExact 10 3 4 = [30,30,30] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_10_3_5 : bitExact 10 3 5 = [42,42] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_10_3_6 : bitExact 10 3 6 = [56] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_10_3_7 : bitExact 10 3 7 = [72] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_11_3_0 : bitExact 11 3 0 = [2,2,2,2,2,2,2,2,2,2] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_11_3_1 : bitExact 11 3 1 = [6,6,6,6,6,6,6,6] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_11_3_2 : bitExact 11 3 2 = [12,12,12,12,12,12,12] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_11_3_3 : bitExact 11 3 3 = [20,20,20,20,20] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_11_3_4 : bitExact 11 3 4 = [30,30,30,30] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_11_3_5 : bitExact 11 3 5 = [42,42,42] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_11_3_6 : bitExact 11 3 6 = [56,56] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_11_3_7 : bitExact 11 3 7 = [72] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_11_3_8 : bitExact 11 3 8 = [90] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_12_3_0 : bitExact 12 3 0 = [2,2,2,2,2,2,2,2,2,2,2,2] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_12_3_1 : bitExact 12 3 1 = [6,6,6,6,6,6,6,6,6,6] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_12_3_2 : bitExact 12 3 2 = [12,12,12,12,12,12,12,12] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_12_3_3 : bitExact 12 3 3 = [20,20,20,20,20,20,20] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_12_3_4 : bitExact 12 3 4 = [30,30,30,30,30] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_12_3_5 : bitExact 12 3 5 = [42,42,42,42] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_12_3_6 : bitExact 12 3 6 = [56,56,56] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_12_3_7 : bitExact 12 3 7 = [72,72] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_12_3_8 : bitExact 12 3 8 = [90] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_12_3_9 : bitExact 12 3 9 = [110] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_13_3_1 : bitExact 13 3 1 = [6,6,6,6,6,6,6,6,6,6,6,6] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_14_3_1 : bitExact 14 3 1 = [6,6,6,6,6,6,6,6,6,6,6,6,6,6] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_15_3_1 : bitExact 15 3 1 = [6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_16_3_1 : bitExact 16 3 1 = [6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6] := by
  rw [bit_exact]
  decide +kernel
theorem bit_keys_4 : bitKeySizes 4 = [(2,0,1),(3,0,1),(3,1,1),(3,2,1),(4,0,3),(4,1,2),(4,2,2),(4,3,1),(5,0,5),(5,1,4),(5,2,4),(5,3,3),(5,4,2),(6,0,8),(6,1,7),(6,2,7),(6,3,5),(6,4,5),(6,5,3),(7,0,12),(7,1,11),(7,2,11),(7,3,9),(7,4,8),(7,5,6),(7,6,5),(8,0,18),(8,1,16),(8,2,16),(8,3,14),(8,4,13),(8,5,10),(8,6,9),(8,7,6),(9,0,24),(9,1,23),(9,2,23),(9,3,20),(9,4,19),(9,5,16),(9,6,14),(9,7,11),(9,8,9),(10,0,33),(10,1,31),(10,2,31),(10,3,28),(10,4,27),(10,5,23),(10,6,21),(10,7,17),(10,8,15),(10,9,11),(11,0,43),(11,1,41),(11,2,41),(11,3,38),(11,4,36),(11,5,32),(11,6,30),(11,7,25),(11,8,22),(11,9,18),(11,10,15),(12,1,53),(13,1,67),(14,1,83),(15,1,102),(16,1,123)] := by
  decide +kernel
theorem bit_cases_2_4_0 : bitExact 2 4 0 = [3] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_3_4_0 : bitExact 3 4 0 = [5] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_3_4_1 : bitExact 3 4 1 = [12] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_3_4_2 : bitExact 3 4 2 = [18] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_4_4_0 : bitExact 4 4 0 = [7,6,9] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_4_4_1 : bitExact 4 4 1 = [18,18] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_4_4_2 : bitExact 4 4 2 = [33,30] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_4_4_3 : bitExact 4 4 3 = [42] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_5_4_0 : bitExact 5 4 0 = [9,7,6,6,9] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_5_4_1 : bitExact 5 4 1 = [24,22,22,24] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_5_4_2 : bitExact 5 4 2 = [45,42,41,42] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_5_4_3 : bitExact 5 4 3 = [72,62,60] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_5_4_4 : bitExact 5 4 4 = [84,79] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_6_4_0 : bitExact 6 4 0 = [11,8,8,6,6,11,8,15] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_6_4_1 : bitExact 6 4 1 = [30,26,24,26,24,26,30] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_6_4_2 : bitExact 6 4 2 = [57,54,54,50,51,51,52] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_6_4_3 : bitExact 6 4 3 = [92,82,80,78,78] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_6_4_4 : bitExact 6 4 4 = [135,114,109,106,105] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_6_4_5 : bitExact 6 4 5 = [150,136,132] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_7_4_0 : bitExact 7 4 0 = [13,9,9,6,6,6,13,6,9,6,6,13] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_7_4_1 : bitExact 7 4 1 = [36,30,30,26,30,26,30,26,24,30,36] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_7_4_2 : bitExact 7 4 2 = [69,63,60,66,59,56,57,57,58,61,66] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_7_4_3 : bitExact 7 4 3 = [112,108,102,96,96,94,94,94,96] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_7_4_4 : bitExact 7 4 4 = [165,144,141,139,133,132,132,131] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_7_4_5 : bitExact 7 4 5 = [228,192,178,174,170,168] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_7_4_6 : bitExact 7 4 6 = [246,219,212,207,204] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_8_4_0 : bitExact 8 4 0 = [15,10,10,6,10,6,6,6,15,6,10,10,6,6,6,15,10,21] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_8_4_1 : bitExact 8 4 1 = [42,34,34,28,28,34,28,34,28,28,24,24,34,28,34,42] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_8_4_2 : bitExact 8 4 2 = [81,72,72,66,78,68,62,65,60,63,66,60,64,69,69,74] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_8_4_3 : bitExact 8 4 3 = [132,124,120,122,112,108,108,110,106,106,108,108,110,114] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_8_4_4 : bitExact 8 4 4 = [195,190,174,166,165,169,158,157,156,156,155,156,159] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_8_4_5 : bitExact 8 4 5 = [270,234,230,220,212,210,208,206,204,204] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_8_4_6 : bitExact 8 4 6 = [357,302,275,270,268,258,255,255,252] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_8_4_7 : bitExact 8 4 7 = [378,334,316,310,304,300] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_9_4_0 : bitExact 9 4 0 = [17,11,11,6,11,6,6,6,6,17,6,11,6,11,6,6,6,6,17,6,11,6,6,17] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_9_4_1 : bitExact 9 4 1 = [48,38,38,30,38,30,30,38,30,38,30,30,30,24,24,38,24,30,38,30,24,38,48] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_9_4_2 : bitExact 9 4 2 = [93,81,81,72,72,90,77,68,73,68,65,60,69,74,63,71,64,69,60,69,74,81,90] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_9_4_3 : bitExact 9 4 3 = [152,140,140,132,142,128,120,122,116,126,118,120,114,116,120,116,118,122,126,132] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_9_4_4 : bitExact 9 4 4 = [225,215,210,204,191,186,185,199,183,177,176,177,176,175,177,177,180,180,183] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_9_4_5 : bitExact 9 4 5 = [312,306,276,266,264,262,248,246,244,244,240,238,238,240,238,240] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_9_4_6 : bitExact 9 4 6 = [413,358,353,331,321,318,324,309,306,303,303,300,299,300] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_9_4_7 : bitExact 9 4 7 = [528,450,406,400,388,376,372,370,366,362,360] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_9_4_8 : bitExact 9 4 8 = [552,487,454,447,445,431,426,426,421] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_10_4_0 : bitExact 10 4 0 = [19,12,12,6,12,6,12,6,6,6,6,19,6,12,6,12,6,12,6,6,6,6,19,6,6,12,12,6,6,6,19,12,27] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_10_4_1 : bitExact 10 4 1 = [54,42,42,32,42,32,32,32,42,32,42,32,32,32,32,24,24,24,42,24,32,42,32,32,24,24,24,42,32,42,54] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_10_4_2 : bitExact 10 4 2 = [105,90,90,78,90,78,78,102,86,74,81,74,70,70,62,75,82,66,78,66,68,75,66,60,75,82,66,78,87,87,96] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_10_4_3 : bitExact 10 4 3 = [172,156,156,144,144,162,144,132,136,132,126,120,142,130,134,122,128,120,124,124,130,120,126,130,136,132,142,150] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_10_4_4 : bitExact 10 4 4 = [255,240,240,230,234,216,206,207,200,229,208,197,198,192,192,195,196,197,192,192,195,198,195,198,201,206,213] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_10_4_5 : bitExact 10 4 5 = [354,342,336,318,302,296,294,304,284,276,274,274,280,270,268,270,268,270,270,268,270,272,276] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_10_4_6 : bitExact 10 4 6 = [469,462,414,402,399,387,370,367,364,380,358,352,349,348,349,346,348,344,345,345,346] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_10_4_7 : bitExact 10 4 7 = [600,522,516,478,466,462,460,442,438,434,436,428,424,422,426,420,420] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_10_4_8 : bitExact 10 4 8 = [747,642,577,570,544,530,525,535,514,509,504,504,499,496,495] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_10_4_9 : bitExact 10 4 9 = [774,684,632,624,610,594,588,586,580,574,570] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_11_4_0 : bitExact 11 4 0 = [21,13,13,6,13,6,13,6,6,6,6,6,6,21,6,13,6,13,6,6,13,6,6,6,6,6,21,6,6,13,6,13,6,6,6,6,6,21,6,13,6,6,21] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_11_4_1 : bitExact 11 4 1 = [60,46,46,34,46,34,46,34,34,34,46,34,46,34,34,34,34,24,34,24,24,24,46,24,34,46,24,34,34,34,24,24,24,46,24,34,46,34,24,46,60] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_11_4_2 : bitExact 11 4 2 = [117,99,99,84,99,84,84,84,114,95,80,89,80,75,80,75,64,64,81,90,69,85,69,72,81,72,69,60,60,81,90,60,69,85,72,81,60,81,90,101,114] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_11_4_3 : bitExact 11 4 3 = [192,172,172,156,172,156,156,182,160,144,150,144,136,136,126,158,142,148,130,140,130,128,134,124,132,142,124,136,142,126,136,144,120,132,142,150,158,168] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_11_4_4 : bitExact 11 4 4 = [285,265,265,250,250,264,241,226,229,226,217,210,259,233,217,220,207,211,202,205,216,219,207,211,202,205,208,213,205,208,211,213,221,228,228,235] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_11_4_5 : bitExact 11 4 5 = [396,378,378,366,360,338,326,326,318,346,320,306,306,300,298,300,316,300,300,294,292,294,296,294,292,296,296,298,302,300,306,312] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_11_4_6 : bitExact 11 4 6 = [525,511,504,470,451,444,441,443,419,409,406,405,436,407,394,391,393,389,390,391,388,389,385,386,387,390,387,388,391,396] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_11_4_7 : bitExact 11 4 7 = [672,664,594,580,576,550,530,526,522,532,506,498,494,492,500,488,484,486,480,480,484,478,478,478,480] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_11_4_8 : bitExact 11 4 8 = [837,732,725,667,653,648,634,613,608,603,625,597,587,582,579,582,577,579,571,570,570,569] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_11_4_9 : bitExact 11 4 9 = [1020,884,794,786,742,726,720,720,696,690,684,688,676,670,666,672,662,660] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_11_4_10 : bitExact 11 4 10 = [1050,931,856,847,817,799,792,806,779,772,765,765,758,753,750] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_12_4_1 : bitExact 12 4 1 = [66,50,50,36,50,36,50,36,36,36,36,36,50,36,50,36,36,36,36,24,36,36,24,24,24,24,50,24,36,50,24,36,36,36,36,24,24,24,24,50,24,24,36,50,36,36,24,24,24,50,36,50,66] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_13_4_1 : bitExact 13 4 1 = [72,54,54,38,54,38,54,38,38,54,38,38,38,38,54,38,54,38,38,38,38,24,38,38,24,38,24,24,24,24,54,24,38,54,24,38,38,24,38,38,24,38,24,24,24,24,54,24,24,38,54,24,38,38,38,24,24,24,24,54,24,38,54,38,24,54,72] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_14_4_1 : bitExact 14 4 1 = [78,58,58,40,58,40,58,40,40,58,40,40,40,40,40,40,58,40,58,40,40,40,40,24,40,40,24,40,40,24,24,24,24,24,24,58,24,40,58,24,40,40,24,40,40,24,40,40,24,24,24,24,24,58,24,24,40,58,24,24,40,40,40,40,24,24,24,24,24,58,24,24,40,58,40,40,24,24,24,58,40,58,78] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_15_4_1 : bitExact 15 4 1 = [84,62,62,42,62,42,62,42,42,62,42,42,62,42,42,42,42,42,42,62,42,62,42,42,42,42,24,42,42,24,42,42,24,24,42,24,24,24,24,24,62,24,42,62,24,42,42,24,42,42,24,24,42,42,24,42,24,24,24,24,24,62,24,24,42,62,24,24,42,42,24,42,42,24,42,24,24,24,24,24,62,24,24,24,42,62,24,42,42,42,24,24,24,24,62,24,42,62,42,24,62,84] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_16_4_1 : bitExact 16 4 1 = [90,66,66,44,66,44,66,44,44,66,44,44,66,44,44,44,44,44,44,44,44,66,44,66,44,44,44,44,24,44,44,24,44,44,24,24,44,44,24,24,24,24,24,24,24,66,24,44,66,24,44,44,24,44,44,24,24,44,44,24,44,44,24,24,24,24,24,24,24,66,24,24,44,66,24,24,44,44,24,24,44,44,24,44,44,24,24,24,24,24,24,66,24,24,24,44,66,24,24,44,44,44,44,24,24,24,24,24,24,66,24,24,44,66,44,44,24,24,24,66,44,66,90] := by
  rw [bit_exact]
  decide +kernel
theorem bit_keys_5 : bitKeySizes 5 = [(2,1,1),(3,0,1),(3,1,1),(3,2,1),(4,0,2),(4,1,3),(4,2,3),(4,3,3),(5,0,5),(5,1,6),(5,2,6),(5,3,6),(5,4,6),(6,0,9),(6,1,11),(6,2,11),(6,3,12),(6,4,11),(6,5,11),(7,0,16),(7,1,18),(7,2,19),(7,3,20),(7,4,20),(7,5,19),(7,6,18),(8,0,25),(8,1,29),(8,2,30),(8,3,32),(8,4,32),(8,5,32),(8,6,30),(8,7,29),(9,1,43),(10,1,63)] := by
  decide +kernel
theorem bit_cases_2_5_1 : bitExact 2 5 1 = [10] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_3_5_0 : bitExact 3 5 0 = [12] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_3_5_1 : bitExact 3 5 1 = [31] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_3_5_2 : bitExact 3 5 2 = [49] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_4_5_0 : bitExact 4 5 0 = [18,18] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_4_5_1 : bitExact 4 5 1 = [64,56,60] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_4_5_2 : bitExact 4 5 2 = [108,102,100] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_4_5_3 : bitExact 4 5 3 = [160,148,140] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_5_5_0 : bitExact 5 5 0 = [24,22,22,24,24] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_5_5_1 : bitExact 5 5 1 = [109,85,78,78,85,84] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_5_5_2 : bitExact 5 5 2 = [191,174,167,168,156,163] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_5_5_3 : bitExact 5 5 3 = [291,274,261,258,248,247] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_5_5_4 : bitExact 5 5 4 = [409,363,348,346,333,326] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_6_5_0 : bitExact 6 5 0 = [30,26,26,24,24,26,30,36,24] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_6_5_1 : bitExact 6 5 1 = [166,118,114,98,98,114,104,138,96,102,102] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_6_5_2 : bitExact 6 5 2 = [298,252,234,244,230,230,246,210,232,218,234] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_6_5_3 : bitExact 6 5 3 = [462,432,440,396,390,393,388,380,360,366,366,370] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_6_5_4 : bitExact 6 5 4 = [658,598,574,556,546,574,530,526,516,514,506] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_6_5_5 : bitExact 6 5 5 = [886,772,742,716,702,716,694,672,662,654,646] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_7_5_0 : bitExact 7 5 0 = [36,30,30,30,26,24,26,30,26,30,36,24,36,24,30,24] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_7_5_1 : bitExact 7 5 1 = [235,155,147,118,114,118,147,114,125,114,114,155,108,120,118,114,120,120] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_7_5_2 : bitExact 7 5 2 = [429,342,336,296,333,297,302,282,282,302,336,264,313,256,273,258,264,283,288] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_7_5_3 : bitExact 7 5 3 = [673,597,564,646,555,532,519,529,518,531,558,536,480,503,474,462,479,492,468,493] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_7_5_4 : bitExact 7 5 4 = [967,920,893,821,804,800,791,774,780,862,767,734,735,719,724,717,726,696,704,715] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_7_5_5 : bitExact 7 5 5 = [1311,1170,1131,1133,1065,1044,1050,1029,1096,1026,1015,999,976,969,960,951,946,939,938] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_7_5_6 : bitExact 7 5 6 = [1705,1477,1383,1342,1309,1284,1348,1313,1311,1243,1226,1218,1203,1212,1189,1176,1161,1150] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_8_5_0 : bitExact 8 5 0 = [42,34,34,34,28,28,24,28,34,28,28,34,28,24,34,42,24,42,24,34,28,42,42,28,24] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_8_5_1 : bitExact 8 5 1 = [316,196,184,138,184,130,126,138,184,130,150,144,124,126,124,184,160,240,120,138,116,130,126,124,132,130,138,156,120] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_8_5_2 : bitExact 8 5 2 = [584,444,432,362,356,434,370,382,364,340,318,330,374,342,382,438,318,406,298,332,326,294,294,304,336,320,384,312,324,324] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_8_5_3 : bitExact 8 5 3 = [924,786,778,706,892,738,682,668,636,679,668,654,652,684,684,716,716,608,660,596,590,558,560,604,578,590,630,552,558,610,590,624] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_8_5_4 : bitExact 8 5 4 = [1336,1222,1170,1248,1108,1074,1042,1084,1040,1010,1018,1044,1026,1050,1210,1044,958,978,930,942,966,914,918,924,933,940,876,914,882,912,924,940] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_8_5_5 : bitExact 8 5 5 = [1820,1752,1652,1544,1512,1608,1468,1451,1416,1434,1400,1400,1416,1560,1418,1368,1360,1386,1312,1312,1294,1302,1288,1290,1284,1288,1248,1250,1264,1242,1258,1256] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_8_5_6 : bitExact 8 5 6 = [2376,2104,2046,1992,1890,1854,1852,1828,1790,1782,1942,1838,1816,1896,1754,1718,1702,1690,1678,1658,1656,1716,1646,1634,1624,1620,1602,1604,1584,1588] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_8_5_7 : bitExact 8 5 7 = [3004,2604,2400,2340,2344,2236,2196,2205,2164,2356,2304,2248,2148,2120,2106,2068,2044,2022,2202,2060,2028,2006,1992,1972,1954,1944,1960,1926,1918] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_9_5_1 : bitExact 9 5 1 = [409,241,225,158,225,146,146,138,158,225,146,177,146,167,138,130,138,138,225,130,177,150,150,241,132,156,124,146,138,138,130,132,120,138,138,138,146,156,144,168,120,138,120] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_10_5_1 : bitExact 10 5 1 = [514,290,270,178,270,162,270,162,150,150,178,270,162,206,162,192,152,192,140,132,150,152,270,150,140,206,192,152,132,152,270,224,366,144,174,132,162,150,132,150,140,132,132,124,152,150,140,140,150,152,144,162,174,120,144,174,120,178,140,174,174,132,120] := by
  rw [bit_exact]
  decide +kernel
theorem bit_keys_6 : bitKeySizes 6 = [(3,0,1),(3,1,1),(3,2,1),(4,0,2),(4,1,2),(4,2,3),(4,3,3),(5,0,4),(5,1,5),(5,2,7),(5,3,7),(5,4,8),(6,1,10),(7,1,19),(8,1,32),(9,1,52),(10,1,81)] := by
  decide +kernel
theorem bit_cases_3_6_0 : bitExact 3 6 0 = [30] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_3_6_1 : bitExact 3 6 1 = [80] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_3_6_2 : bitExact 3 6 2 = [133] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_4_6_0 : bitExact 4 6 0 = [60,54] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_4_6_1 : bitExact 4 6 1 = [188,180] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_4_6_2 : bitExact 4 6 2 = [397,356,350] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_4_6_3 : bitExact 4 6 3 = [554,520,500] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_5_6_0 : bitExact 5 6 0 = [84,78,78,78] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_5_6_1 : bitExact 5 6 1 = [344,314,306,306,300] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_5_6_2 : bitExact 5 6 2 = [889,717,672,666,671,650,630] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_5_6_3 : bitExact 5 6 3 = [1287,1182,1125,1100,1060,1059,1020] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_5_6_4 : bitExact 5 6 4 = [1739,1655,1569,1528,1499,1467,1430,1415] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_6_6_1 : bitExact 6 6 1 = [548,464,456,432,432,428,456,456,408,420] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_7_6_1 : bitExact 7 6 1 = [800,638,630,626,564,540,554,568,534,568,630,528,564,504,534,516,600,516,504] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_8_6_1 : bitExact 8 6 1 = [1100,836,828,812,708,696,636,684,724,672,648,708,652,612,724,828,612,696,600,652,612,696,708,620,600,600,672,588,612,600,576,660] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_9_6_1 : bitExact 9 6 1 = [1448,1058,1050,1022,864,1022,840,732,720,822,896,798,774,868,758,758,696,786,688,868,778,896,1050,696,840,696,684,758,706,664,758,714,774,668,774,708,972,714,660,648,768,660,732,660,660,696,720,668,648,648,660,780] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_10_6_1 : bitExact 10 6 1 = [1844,1304,1296,1256,1032,1256,996,828,996,804,792,968,1084,932,908,1044,932,880,880,860,756,908,772,1044,752,880,1044,912,780,1084,1296,780,996,792,756,880,808,860,724,860,788,744,788,880,732,808,804,996,996,844,744,1032,732,912,788,720,720,696,864,732,684,804,720,720,696,732,792,780,752,708,772,732,720,864,720,792,688,732,720,732,828] := by
  rw [bit_exact]
  decide +kernel
theorem bit_keys_7 : bitKeySizes 7 = [(3,1,1),(4,1,2),(5,1,4),(6,1,9),(7,1,17),(8,1,31)] := by
  decide +kernel
theorem bit_cases_3_7_1 : bitExact 3 7 1 = [210] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_4_7_1 : bitExact 4 7 1 = [660,600] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_5_7_1 : bitExact 5 7 1 = [1320,1230,1192,1158] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_6_7_1 : bitExact 6 7 1 = [2220,2100,2076,1924,1980,1926,1860,1800,1980] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_7_7_1 : bitExact 7 7 1 = [3360,3210,2976,2800,2692,2772,2814,2664,2586,2680,2778,2772,2526,2472,2520,2490,2700] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_8_7_1 : bitExact 8 7 1 = [4740,4560,4020,3820,3972,3532,3636,3528,3612,3510,3420,3360,3382,3618,3618,3660,3456,3450,3168,3366,3208,3168,3240,3720,3144,3336,3024,3240,3240,3180,3096] := by
  rw [bit_exact]
  decide +kernel
theorem bit_keys_8 : bitKeySizes 8 = [(4,1,1),(5,1,3),(6,1,6)] := by
  decide +kernel
theorem bit_cases_4_8_1 : bitExact 4 8 1 = [2100] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_5_8_1 : bitExact 5 8 1 = [5880,4980,4740] := by
  rw [bit_exact]
  decide +kernel
theorem bit_cases_6_8_1 : bitExact 6 8 1 = [10560,9300,9080,8780,8412,8460] := by
  rw [bit_exact]
  decide +kernel
theorem bit_unique_count :
    ((List.range' 3 6).map (fun r => ((bitKeySizes r).map (fun t => t.2.2)).sum)).sum =
      2540 ∧ 1677+1117 = 2540+254 := by
  rw [show List.range' 3 6 = [3,4,5,6,7,8] by decide]
  simp only [List.map_cons,List.map_nil,bit_keys_3,bit_keys_4,bit_keys_5,
    bit_keys_6,bit_keys_7,bit_keys_8]
  decide +kernel
end Circle
