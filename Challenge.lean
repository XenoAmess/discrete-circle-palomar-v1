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
def flux (t h : E → V) (xs : List E) (f : V → Int) :=
  tot xs (fun e => f (t e)-f (h e))
def balanced (t h : E → V) (xs : List E) := ∀ f, flux t h xs f = 0
def joined (t h : E → V) (xs : List E) :=
  ∀ P : V → Prop, (∀ e ∈ xs, P (t e) ↔ P (h e)) → ∀ x y, P x → P y
def seenVertex (t : E → V) (x : V) (w : List E) (z : V) :=
  z=x ∨ ∃ e ∈ w, t e=z
def diagramVisits (t : E → V) (b : E → Nat) (f : V → Fin n)
    (xs : List E) (p : Fin n) := tot xs (fun e => arc (f (t e)) (b e) p)
def outCount [DecidableEq V] (t : E → V) (xs : List E) (x : V) :=
  tot xs (fun e => if t e=x then 1 else 0)
def cycleList (t h : E → V) (ws : List (List E)) :=
  ∀ w ∈ ws, w ≠ [] ∧ (w.map t).Nodup ∧ ∃ z, traceWalk t h z w z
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
variable {V E A : Type} {n : Nat} [NeZero n]
noncomputable def markSV (P : Prop) : Int :=
  @ite Int P (Classical.propDecidable P) 1 0
theorem yesSV {P : Prop} (p : P) : markSV P = 1 := by sorry
theorem noSV {P : Prop} (p : ¬P) : markSV P = 0 := by sorry
theorem congrSV {P Q : Prop} (h : P ↔ Q) : markSV P = markSV Q := by sorry
theorem singleSV (xs : List A) (P : A → Prop)
    (nd : xs.Nodup) (a : A) (ha : a ∈ xs) (p : P a)
    (u : ∀ b ∈ xs, P b → b=a) :
    tot xs (fun b => markSV (P b)) = 1 := by sorry
omit [NeZero n] in
theorem commuteSV (l : List A) (f : A → Fin n → Int) :
    tot l (fun a => S (f a)) = S (fun i => tot l (fun a => f a i)) := by sorry
def pinSV (P : (V → Fin n) → Prop) (free : List V) (g f : V → Fin n)
    (keys : List V) :=
  P f ∧ ∀ x ∈ keys, x ∉ free → f x = g x
omit [NeZero n] in
theorem countSV (l : List (V → Fin n)) (nd : l.Nodup) (all : ∀ f, f ∈ l)
    (P : (V → Fin n) → Prop) (keys : List V)
    (unique : ∀ g : V → Fin n, ∃ a, pinSV P [] g a keys ∧
      ∀ f, pinSV P [] g f keys → f=a)
    (free : List V) (nod : free.Nodup) (sub : free ⊆ keys) (g : V → Fin n) :
    tot l (fun f => markSV (pinSV P free g f keys)) = (n : Int)^free.length := by sorry
def linkSV (t h : E → V) (x y : V) := ∃ w, traceWalk t h x w y
def reversesSV (t h : E → V) := ∀ x y, linkSV t h x y → linkSV t h y x
theorem joinSV (t h : E → V) {x y z : V} (a : linkSV t h x y) (b : linkSV t h y z) :
    linkSV t h x z := by sorry
theorem reverseSV (t h : E → V) (es : List E) (all : ∀ e, e ∈ es)
    (b : balanced t h es) : reversesSV t h := by sorry
def rootsSV (t h : E → V) (keys : List V) :=
  keys.Nodup ∧ (∀ x ∈ keys, ∀ y ∈ keys, linkSV t h x y → x=y) ∧
    ∀ z, ∃ x ∈ keys, linkSV t h x z
theorem roots_existSV (t h : E → V) (rev : reversesSV t h)
    (vs : List V) (all : ∀ x, x∈vs) (anchor : V) :
    ∃ free, rootsSV t h (anchor::free) := by sorry
theorem rootedSV (t h : E → V) (d : E → Fin n)
    (rev : reversesSV t h) (test : simpleTest t h d)
    (keys : List V) (c : rootsSV t h keys) (g : V → Fin n) :
    ∃ a, pinSV (respects t h d) [] g a keys ∧
      ∀ f, pinSV (respects t h d) [] g f keys → f=a := by sorry
theorem count_graphSV (t h : E → V) (d : E → Fin n) (rev : reversesSV t h)
    (anchor : V) (free : List V) (c : rootsSV t h (anchor::free))
    (l : List (V → Fin n)) (nd : l.Nodup) (all : ∀ f, f∈l) :
    tot l (fun f => markSV (respects t h d f ∧ f anchor=0)) =
      markSV (simpleTest t h d) * (n : Int)^free.length := by sorry
def subsSV : List A → List (List A)
  | [] => [[]]
  | x::xs => subsSV xs ++ (subsSV xs).map (x::·)
theorem sizeSV (xs : List A) : (subsSV xs).length = 2^xs.length := by sorry
theorem sumDiffSV (xs : List A) (u v : A → Int) :
    tot xs (fun x => u x - v x) = tot xs u - tot xs v := by sorry
theorem expandSV (xs : List A) (f : List A → Int) :
    tot (subsSV xs) (fun ys => (-1:Int)^ys.length * f ys) =
      (match xs with
      | [] => f []
      | a::as => tot (subsSV as) (fun ys => (-1:Int)^ys.length * f ys)
            - tot (subsSV as) (fun ys => (-1:Int)^ys.length * f (a::ys))) := by sorry
theorem ieSV (l : List V) (P : V → Prop) (bad : A → V → Prop) (xs : List A) :
    tot l (fun f => markSV (P f ∧ ∀ a ∈ xs, ¬bad a f)) =
      tot (subsSV xs) (fun ys => (-1:Int)^ys.length *
        tot l (fun f => markSV (P f ∧ ∀ a ∈ ys, bad a f))) := by sorry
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
    respects t h d f ∧ ∀ a ∈ ys, f (u a) = f (v a) := by sorry
theorem injectSV (t h : E → V) (u v : A → V)
    (ys : List A) (x y : V) (r : linkSV t h x y) :
    linkSV (endSV t u v ys) (endSV h v u ys) x y := by sorry
theorem reversibleSV (t h : E → V) (rev : reversesSV t h)
    (u v : A → V) (ys : List A) : reversesSV (endSV t u v ys) (endSV h v u ys) := by sorry
theorem sieveSV (t h : E → V) (d : E → Fin n) (rev : reversesSV t h)
    (u v : A → V) (xs : List A) (anchor : V) (free : List A → List V)
    (c : ∀ ys ∈ subsSV xs, rootsSV (endSV t u v ys) (endSV h v u ys) (anchor::free ys))
    (l : List (V → Fin n)) (nd : l.Nodup) (all : ∀ f, f∈l) :
    tot l (fun f => markSV ((respects t h d f ∧ f anchor=0) ∧
      ∀ a ∈ xs, f (u a) ≠ f (v a))) =
    tot (subsSV xs) (fun ys => (-1:Int)^ys.length *
      (markSV (simpleTest (endSV t u v ys) (endSV h v u ys) (dispSV d ys)) *
        (n : Int)^(free ys).length)) := by sorry
theorem supergraphSV (t h : E → V) (u v : A → V) (ys : List A)
    (a b : List V) (ca : rootsSV t h a)
    (cb : rootsSV (endSV t u v ys) (endSV h v u ys) b)
    (rev : reversesSV t h) :
    b.length ≤ a.length ∧
    (b.length = a.length → ∀ z ∈ ys, linkSV t h (u z) (v z)) := by sorry
end Circle
namespace Circle
variable {V E A : Type} {r s n m : Nat}
def shortResT (r s n m : Nat) (a b : Times) :=
  ∀ xs : List Nat, xs.Nodup → xs ⊆ List.range r → ∀ u ≤ s,
    (xs.map a).sum % n = u ↔ (xs.map b).sum % m = u
theorem nonemptyResT (a b : Times) :
    shortResT r s n m a b ↔
    ∀ xs : List Nat, xs ≠ [] → xs.Nodup → xs ⊆ List.range r → ∀ u ≤ s,
      (xs.map a).sum % n = u ↔ (xs.map b).sum % m = u := by sorry
def weightResT (n : Nat) [NeZero n] (a : Times) (label : E → Option Nat) (e : E) : Fin n :=
  match label e with
  | none => inv 1
  | some i => Fin.ofNat n (a i)
theorem gainResT [NeZero n] (a : Times) (label : E → Option Nat) (w : List E) :
    gainSum (weightResT n a label) w + Fin.ofNat n (w.filter (fun e => (label e).isNone)).length =
    Fin.ofNat n ((w.filterMap label).map a).sum := by sorry
theorem zeroResT [NeZero n] (a : Times) (label : E → Option Nat) (w : List E)
    (h : (w.filter (fun e => (label e).isNone)).length < n) :
    gainSum (weightResT n a label) w = 0 ↔
      ((w.filterMap label).map a).sum % n = (w.filter (fun e => (label e).isNone)).length := by sorry
theorem nodupResT (label : E → Option A)
    (inj : ∀ e f i, label e = some i → label f = some i → e = f)
    (w : List E) (nd : w.Nodup) : (w.filterMap label).Nodup := by sorry
theorem walkResT [NeZero n] [NeZero m] (label : E → Option Nat) (back : List E)
    (inj : ∀ e f i, label e = some i → label f = some i → e = f)
    (lt : ∀ e i, label e = some i → i < r)
    (cover : ∀ e, label e = none → e ∈ back) (size : back.length ≤ s)
    (a b : Times) (hn : s < n) (hm : s < m) (eq : shortResT r s n m a b)
    (w : List E) (nd : w.Nodup) :
    gainSum (weightResT n a label) w = 0 ↔ gainSum (weightResT m b label) w = 0 := by sorry
theorem transferResT [NeZero n] [NeZero m] (t h : E → V) (d : E → Fin n) (f : E → Fin m)
    (test : ∀ w : List E, w.Nodup → (gainSum d w = 0 ↔ gainSum f w = 0)) :
    simpleTest t h d ↔ simpleTest t h f := by sorry
theorem simpleResT [NeZero n] [NeZero m] (t h : E → V) (label : E → Option Nat) (back : List E)
    (inj : ∀ e f i, label e = some i → label f = some i → e = f)
    (lt : ∀ e i, label e = some i → i < r)
    (cover : ∀ e, label e = none → e ∈ back) (size : back.length ≤ s)
    (a b : Times) (hn : s < n) (hm : s < m) (eq : shortResT r s n m a b) :
    simpleTest t h (weightResT n a label) ↔ simpleTest t h (weightResT m b label) := by sorry
theorem projectResT [NeZero n] (d : E → Fin n) (ys : List A) (w : List (edgesSV E ys)) :
    gainSum (dispSV d ys) w = gainSum d (w.filterMap Sum.getLeft?) := by sorry
theorem sieveResT [NeZero n] [NeZero m] (t h : E → V) (p q : A → V) (ys : List A)
    (label : E → Option Nat) (back : List E)
    (inj : ∀ e f i, label e = some i → label f = some i → e = f)
    (lt : ∀ e i, label e = some i → i < r)
    (cover : ∀ e, label e = none → e ∈ back) (size : back.length ≤ s)
    (a b : Times) (hn : s < n) (hm : s < m) (eq : shortResT r s n m a b) :
    simpleTest (endSV t p q ys) (endSV h q p ys) (dispSV (weightResT n a label) ys) ↔
    simpleTest (endSV t p q ys) (endSV h q p ys) (dispSV (weightResT m b label) ys) := by sorry
end Circle
