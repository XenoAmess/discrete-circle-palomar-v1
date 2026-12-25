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
def tabBlocks (k : Nat) :=
  (List.range 32).filter fun m => ((List.range 5).filter (fun i => m.testBit i)).length == k
def tabInter (k h : Nat) :=
  (tabBlocks k).flatMap fun a =>
    ((tabBlocks k).filter (fun b => a < b && (a &&& b) ∈ tabBlocks h)).map (a,·)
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
theorem bitSuccess_lt (n a : Nat) (ls : List Nat) : bitSuccess n a ls < 2^(n^ls.length) := by sorry
theorem ones_testBit (w j : Nat) : (bitOnes w).testBit j = true ↔ j<w := by sorry
theorem band_testBit (w lo hi j : Nat) (hw : 0<w) (h : lo ≤ hi) :
    (bitBand w lo hi).testBit j = true ↔ lo ≤ j/w ∧ j/w < hi := by sorry
theorem ones_stepBit (p k : Nat) :
    bitOnes (p*(k+1)) = 2^p * bitOnes (p*k) + bitOnes p := by sorry
theorem ones_dvdBit (p k : Nat) : bitOnes p ∣ bitOnes (p*k) := by sorry
theorem repeat_stepBit (p k : Nat) (hp : 0<p) :
    bitOnes (p*(k+1)) / bitOnes p = 2^p * (bitOnes (p*k) / bitOnes p) + 1 := by sorry
theorem repeat_testBit (p k a : Nat) (hp : 0<p) (ha : a<2^p) (j : Nat) (hj : j<p*k) :
    (a * (bitOnes (p*k) / bitOnes p)).testBit j = a.testBit (j%p) := by sorry
def distBit (n x y : Nat) := if x ≤ y then y-x else n+y-x
theorem period_testBit (n w y b j : Nat) (hw : 0<w) (hy : y<n) (hb : b≤n) :
    (bitPeriod n w y b).testBit j = true ↔ j/w<n ∧ distBit n (j/w) y < b := by sorry
theorem period_ltBit (n w y b : Nat) (hw : 0<w) (hy : y<n) (hb : b≤n) :
    bitPeriod n w y b < 2^(w*n) := by sorry
theorem hits_testBit (n N w y b j : Nat) (hw : 0<w) (hy : y<n) (hb : b≤n)
    (d : w*n ∣ N) (hj : j<N) :
    (bitHits n N w y b).testBit j = true ↔ distBit n (j/w%n) y < b := by sorry
variable {n : Nat} [NeZero n]
theorem one_hitBit (x y : Fin n) (i : Nat) (hi : i<n) :
    x + Fin.ofNat n i = y ↔ distBit n x.val y.val = i := by sorry
theorem arc_distBit (x y : Fin n) (b : Nat) (hb : b≤n) :
    arc x b y = if distBit n x.val y.val < b then 1 else 0 := by sorry
theorem arc_boundsBit (x y : Fin n) (b : Nat) (hb : b≤n) :
    0 ≤ arc x b y ∧ arc x b y ≤ 1 := by sorry
theorem arc_hitBit (N w y b j : Nat) (hw : 0<w) (hy : y<n) (hb : b≤n)
    (d : w*n ∣ N) (hj : j<N) :
    (bitHits n N w y b).testBit j = true ↔
      1 ≤ arc (Fin.ofNat n (j/w)) b (Fin.ofNat n y) := by sorry
def freeBit (j : Nat) : List Nat → Profile n
  | [] => fun _ => 0
  | b::bs => fun v => arc (Fin.ofNat n (j/n^bs.length)) b v + freeBit j bs v
theorem free_nonnegBit (j : Nat) (ls : List Nat) (h : ∀ b∈ls, b≤n) (v : Fin n) :
    0 ≤ freeBit j ls v := by sorry
theorem state_testBit (N y : Nat) (ls : List Nat) (j : Nat) (h : ∀ b∈ls, b≤n)
    (hy : y<n) (d : n^ls.length ∣ N) (hj : j<N) :
    ((bitState n N y ls).1.testBit j = true ↔ 1 ≤ freeBit j ls (Fin.ofNat n y)) ∧
    ((bitState n N y ls).2.testBit j = true ↔ 2 ≤ freeBit j ls (Fin.ofNat n y)) := by sorry
theorem anchor_testBit (a y : Nat) (ha : a≤n) (hy : y<n) :
    arc (0 : Fin n) a (Fin.ofNat n y) = if y<a then 1 else 0 := by sorry
theorem across_testBit (a : Nat) (ls : List Nat) (j t : Nat) (ha : a≤n) (h : ∀ b∈ls, b≤n)
    (hj : j<n^ls.length) (ht : t≤n) :
    (bitAcross n (n^ls.length) a ls t).testBit j = true ↔
      ∀ y, y<t → 2 ≤ arc (0 : Fin n) a (Fin.ofNat n y) + freeBit j ls (Fin.ofNat n y) := by sorry
theorem bitSuccess_iff (a : Nat) (ls : List Nat) (j : Nat) (ha : a≤n) (h : ∀ b∈ls, b≤n)
    (hj : j<n^ls.length) :
    (bitSuccess n a ls).testBit j = true ↔
      ∀ v, 2 ≤ arc (0 : Fin n) a v + freeBit j ls v := by sorry
theorem free_modBit (j : Nat) (ls : List Nat) (v : Fin n) :
    freeBit (j % n^ls.length) ls v = freeBit j ls v := by sorry
theorem range_blocksBit (n w : Nat) (f : Nat → Int) :
    tot (List.range (w*n)) f =
      tot (List.range n) (fun x => tot (List.range w) (fun y => f (w*x+y))) := by sorry
theorem site_listBit (n : Nat) [NeZero n] :
    (List.range n).map (Fin.ofNat n) = List.finRange n := by sorry
theorem tot_congrBit {A : Type} (l : List A) (f g : A → Int) (h : ∀ i∈l, f i = g i) :
    tot l f = tot l g := by sorry
theorem free_blockBit (x j b : Nat) (bs : List Nat) (hj : j<n^bs.length) (v : Fin n) :
    freeBit (n^bs.length*x+j) (b::bs) v = arc (Fin.ofNat n x) b v + freeBit j bs v := by sorry
theorem placement_profileBit (ls : List Nat) (f : Profile n) :
    placements ls f =
      tot (List.range (n^ls.length)) (fun j => covered (fun v => f v + freeBit j ls v)) := by sorry
theorem bitSuccess_count (n : Nat) [NeZero n] (a : Nat) (ls : List Nat)
    (ha : a ≤ n) (hb : ∀ b ∈ ls, b ≤ n) :
    placements ls (arc (0 : Fin n) a) =
      tot (List.range (n^ls.length)) (fun j => if (bitSuccess n a ls).testBit j then 1 else 0) := by sorry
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
    2^(16*k) = 1+65535*((2^(16*k)-1)/65535) := by sorry
theorem bit_mask_next (k : Nat) :
    (2^(16*(k+1))-1)/65535 = 1 + 65536*((2^(16*k)-1)/65535) := by sorry
theorem bit_and_block (x y : Nat) :
    x &&& (1+65536*y) = (if x.testBit 0 then 1 else 0) + 65536*((x >>> 16) &&& y) := by sorry
theorem bit_column_succ (k x : Nat) :
    bitColumn (k+1) x =
      ((if x.testBit 0 then 1 else 0) + bitColumn k (x >>> 16)) % 65535 := by sorry
theorem bit_column_le (k x : Nat) : bitColumn k x ≤ k := by sorry
theorem bit_column_step (k x i : Nat) (h : k+1 < 65535) :
    bitColumn (k+1) (x >>> i) =
      (if x.testBit i then 1 else 0) + bitColumn k ((x >>> 16) >>> i) := by sorry
theorem bit_pop_step (k x : Nat) (h : k+1 < 65535) :
    (bitPop (k+1) x : Int) = tot (List.range 16) (fun i => if x.testBit i then 1 else 0) +
      (bitPop k (x >>> 16) : Int) := by sorry
theorem bit_pop_spec (k x : Nat) (h : k < 65535) :
    (bitPop k x : Int) = tot (List.range (16*k)) (fun i => if x.testBit i then 1 else 0) := by sorry
theorem bit_pad (N m x : Nat) (hx : x < 2^N) :
    tot (List.range (N+m)) (fun i => if x.testBit i then 1 else 0) =
      tot (List.range N) (fun i => if x.testBit i then 1 else 0) := by sorry
theorem bit_tally_spec (N x : Nat) (hx : x < 2^N) :
    bitTally N x = tot (List.range N) (fun i => if x.testBit i then 1 else 0) := by sorry
theorem bit_result_correct (n : Nat) [NeZero n] (a : Nat) (ls : List Nat)
    (ha : a ≤ n) (hb : ∀ b ∈ ls, b ≤ n) :
    bitResult n (a::ls) = placements ls (arc (0 : Fin n) a) := by sorry
theorem bit_bounded {n b : Nat} {xs : List Nat} (h : tabOrd n b xs) :
    ∀ x ∈ xs, x ≤ n := by sorry
def bitReference (n : Nat) [NeZero n] : List Nat → Int
  | [] => 0
  | a::ls => placements ls (arc (0 : Fin n) a)
def bitExact (n r s : Nat) [NeZero n] :=
  (tabLengths n r 1 (2*n+s)).map (bitReference n)
theorem bit_exact (n r s : Nat) [NeZero n] : bitExact n r s = bitGroup n r s := by sorry
theorem bit_lookup (n r s a : Nat) [NeZero n] (ls : List Nat)
    (hr : (a::ls).length = r) (hm : (a::ls).sum = 2*n+s) (ho : tabOrd n 1 (a::ls)) :
    (bitExact n r s)[(tabLengths n r 1 (2*n+s)).idxOf (a::ls)]? =
      some (placements ls (arc (0 : Fin n) a)) := by sorry
def bitKeySizes (r : Nat) :=
  (tabKeys r).map fun (n,s) => (n,s,(tabLengths n r 1 (2*n+s)).length)
theorem bit_keys_3 : bitKeySizes 3 = [(3,0,1),(4,0,1),(4,1,1),(5,0,2),(5,1,1),(5,2,1),(6,0,3),(6,1,2),(6,2,1),(6,3,1),(7,0,4),(7,1,3),(7,2,2),(7,3,1),(7,4,1),(8,0,5),(8,1,4),(8,2,3),(8,3,2),(8,4,1),(8,5,1),(9,0,7),(9,1,5),(9,2,4),(9,3,3),(9,4,2),(9,5,1),(9,6,1),(10,0,8),(10,1,7),(10,2,5),(10,3,4),(10,4,3),(10,5,2),(10,6,1),(10,7,1),(11,0,10),(11,1,8),(11,2,7),(11,3,5),(11,4,4),(11,5,3),(11,6,2),(11,7,1),(11,8,1),(12,0,12),(12,1,10),(12,2,8),(12,3,7),(12,4,5),(12,5,4),(12,6,3),(12,7,2),(12,8,1),(12,9,1),(13,1,12),(14,1,14),(15,1,16),(16,1,19)] := by sorry
theorem bit_cases_3_3_0 : bitExact 3 3 0 = [2] := by sorry
theorem bit_cases_4_3_0 : bitExact 4 3 0 = [2] := by sorry
theorem bit_cases_4_3_1 : bitExact 4 3 1 = [6] := by sorry
theorem bit_cases_5_3_0 : bitExact 5 3 0 = [2,2] := by sorry
theorem bit_cases_5_3_1 : bitExact 5 3 1 = [6] := by sorry
theorem bit_cases_5_3_2 : bitExact 5 3 2 = [12] := by sorry
theorem bit_cases_6_3_0 : bitExact 6 3 0 = [2,2,2] := by sorry
theorem bit_cases_6_3_1 : bitExact 6 3 1 = [6,6] := by sorry
theorem bit_cases_6_3_2 : bitExact 6 3 2 = [12] := by sorry
theorem bit_cases_6_3_3 : bitExact 6 3 3 = [20] := by sorry
theorem bit_cases_7_3_0 : bitExact 7 3 0 = [2,2,2,2] := by sorry
theorem bit_cases_7_3_1 : bitExact 7 3 1 = [6,6,6] := by sorry
theorem bit_cases_7_3_2 : bitExact 7 3 2 = [12,12] := by sorry
theorem bit_cases_7_3_3 : bitExact 7 3 3 = [20] := by sorry
theorem bit_cases_7_3_4 : bitExact 7 3 4 = [30] := by sorry
theorem bit_cases_8_3_0 : bitExact 8 3 0 = [2,2,2,2,2] := by sorry
theorem bit_cases_8_3_1 : bitExact 8 3 1 = [6,6,6,6] := by sorry
theorem bit_cases_8_3_2 : bitExact 8 3 2 = [12,12,12] := by sorry
theorem bit_cases_8_3_3 : bitExact 8 3 3 = [20,20] := by sorry
theorem bit_cases_8_3_4 : bitExact 8 3 4 = [30] := by sorry
theorem bit_cases_8_3_5 : bitExact 8 3 5 = [42] := by sorry
theorem bit_cases_9_3_0 : bitExact 9 3 0 = [2,2,2,2,2,2,2] := by sorry
theorem bit_cases_9_3_1 : bitExact 9 3 1 = [6,6,6,6,6] := by sorry
theorem bit_cases_9_3_2 : bitExact 9 3 2 = [12,12,12,12] := by sorry
theorem bit_cases_9_3_3 : bitExact 9 3 3 = [20,20,20] := by sorry
theorem bit_cases_9_3_4 : bitExact 9 3 4 = [30,30] := by sorry
theorem bit_cases_9_3_5 : bitExact 9 3 5 = [42] := by sorry
theorem bit_cases_9_3_6 : bitExact 9 3 6 = [56] := by sorry
theorem bit_cases_10_3_0 : bitExact 10 3 0 = [2,2,2,2,2,2,2,2] := by sorry
theorem bit_cases_10_3_1 : bitExact 10 3 1 = [6,6,6,6,6,6,6] := by sorry
theorem bit_cases_10_3_2 : bitExact 10 3 2 = [12,12,12,12,12] := by sorry
theorem bit_cases_10_3_3 : bitExact 10 3 3 = [20,20,20,20] := by sorry
theorem bit_cases_10_3_4 : bitExact 10 3 4 = [30,30,30] := by sorry
theorem bit_cases_10_3_5 : bitExact 10 3 5 = [42,42] := by sorry
theorem bit_cases_10_3_6 : bitExact 10 3 6 = [56] := by sorry
theorem bit_cases_10_3_7 : bitExact 10 3 7 = [72] := by sorry
theorem bit_cases_11_3_0 : bitExact 11 3 0 = [2,2,2,2,2,2,2,2,2,2] := by sorry
theorem bit_cases_11_3_1 : bitExact 11 3 1 = [6,6,6,6,6,6,6,6] := by sorry
theorem bit_cases_11_3_2 : bitExact 11 3 2 = [12,12,12,12,12,12,12] := by sorry
theorem bit_cases_11_3_3 : bitExact 11 3 3 = [20,20,20,20,20] := by sorry
theorem bit_cases_11_3_4 : bitExact 11 3 4 = [30,30,30,30] := by sorry
theorem bit_cases_11_3_5 : bitExact 11 3 5 = [42,42,42] := by sorry
theorem bit_cases_11_3_6 : bitExact 11 3 6 = [56,56] := by sorry
theorem bit_cases_11_3_7 : bitExact 11 3 7 = [72] := by sorry
theorem bit_cases_11_3_8 : bitExact 11 3 8 = [90] := by sorry
theorem bit_cases_12_3_0 : bitExact 12 3 0 = [2,2,2,2,2,2,2,2,2,2,2,2] := by sorry
theorem bit_cases_12_3_1 : bitExact 12 3 1 = [6,6,6,6,6,6,6,6,6,6] := by sorry
theorem bit_cases_12_3_2 : bitExact 12 3 2 = [12,12,12,12,12,12,12,12] := by sorry
theorem bit_cases_12_3_3 : bitExact 12 3 3 = [20,20,20,20,20,20,20] := by sorry
theorem bit_cases_12_3_4 : bitExact 12 3 4 = [30,30,30,30,30] := by sorry
theorem bit_cases_12_3_5 : bitExact 12 3 5 = [42,42,42,42] := by sorry
theorem bit_cases_12_3_6 : bitExact 12 3 6 = [56,56,56] := by sorry
theorem bit_cases_12_3_7 : bitExact 12 3 7 = [72,72] := by sorry
theorem bit_cases_12_3_8 : bitExact 12 3 8 = [90] := by sorry
theorem bit_cases_12_3_9 : bitExact 12 3 9 = [110] := by sorry
theorem bit_cases_13_3_1 : bitExact 13 3 1 = [6,6,6,6,6,6,6,6,6,6,6,6] := by sorry
theorem bit_cases_14_3_1 : bitExact 14 3 1 = [6,6,6,6,6,6,6,6,6,6,6,6,6,6] := by sorry
theorem bit_cases_15_3_1 : bitExact 15 3 1 = [6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6] := by sorry
theorem bit_cases_16_3_1 : bitExact 16 3 1 = [6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6] := by sorry
theorem bit_keys_4 : bitKeySizes 4 = [(2,0,1),(3,0,1),(3,1,1),(3,2,1),(4,0,3),(4,1,2),(4,2,2),(4,3,1),(5,0,5),(5,1,4),(5,2,4),(5,3,3),(5,4,2),(6,0,8),(6,1,7),(6,2,7),(6,3,5),(6,4,5),(6,5,3),(7,0,12),(7,1,11),(7,2,11),(7,3,9),(7,4,8),(7,5,6),(7,6,5),(8,0,18),(8,1,16),(8,2,16),(8,3,14),(8,4,13),(8,5,10),(8,6,9),(8,7,6),(9,0,24),(9,1,23),(9,2,23),(9,3,20),(9,4,19),(9,5,16),(9,6,14),(9,7,11),(9,8,9),(10,0,33),(10,1,31),(10,2,31),(10,3,28),(10,4,27),(10,5,23),(10,6,21),(10,7,17),(10,8,15),(10,9,11),(11,0,43),(11,1,41),(11,2,41),(11,3,38),(11,4,36),(11,5,32),(11,6,30),(11,7,25),(11,8,22),(11,9,18),(11,10,15),(12,1,53),(13,1,67),(14,1,83),(15,1,102),(16,1,123)] := by sorry
theorem bit_cases_2_4_0 : bitExact 2 4 0 = [3] := by sorry
theorem bit_cases_3_4_0 : bitExact 3 4 0 = [5] := by sorry
theorem bit_cases_3_4_1 : bitExact 3 4 1 = [12] := by sorry
theorem bit_cases_3_4_2 : bitExact 3 4 2 = [18] := by sorry
theorem bit_cases_4_4_0 : bitExact 4 4 0 = [7,6,9] := by sorry
theorem bit_cases_4_4_1 : bitExact 4 4 1 = [18,18] := by sorry
theorem bit_cases_4_4_2 : bitExact 4 4 2 = [33,30] := by sorry
theorem bit_cases_4_4_3 : bitExact 4 4 3 = [42] := by sorry
theorem bit_cases_5_4_0 : bitExact 5 4 0 = [9,7,6,6,9] := by sorry
theorem bit_cases_5_4_1 : bitExact 5 4 1 = [24,22,22,24] := by sorry
theorem bit_cases_5_4_2 : bitExact 5 4 2 = [45,42,41,42] := by sorry
theorem bit_cases_5_4_3 : bitExact 5 4 3 = [72,62,60] := by sorry
theorem bit_cases_5_4_4 : bitExact 5 4 4 = [84,79] := by sorry
theorem bit_cases_6_4_0 : bitExact 6 4 0 = [11,8,8,6,6,11,8,15] := by sorry
theorem bit_cases_6_4_1 : bitExact 6 4 1 = [30,26,24,26,24,26,30] := by sorry
theorem bit_cases_6_4_2 : bitExact 6 4 2 = [57,54,54,50,51,51,52] := by sorry
theorem bit_cases_6_4_3 : bitExact 6 4 3 = [92,82,80,78,78] := by sorry
theorem bit_cases_6_4_4 : bitExact 6 4 4 = [135,114,109,106,105] := by sorry
theorem bit_cases_6_4_5 : bitExact 6 4 5 = [150,136,132] := by sorry
theorem bit_cases_7_4_0 : bitExact 7 4 0 = [13,9,9,6,6,6,13,6,9,6,6,13] := by sorry
theorem bit_cases_7_4_1 : bitExact 7 4 1 = [36,30,30,26,30,26,30,26,24,30,36] := by sorry
theorem bit_cases_7_4_2 : bitExact 7 4 2 = [69,63,60,66,59,56,57,57,58,61,66] := by sorry
theorem bit_cases_7_4_3 : bitExact 7 4 3 = [112,108,102,96,96,94,94,94,96] := by sorry
theorem bit_cases_7_4_4 : bitExact 7 4 4 = [165,144,141,139,133,132,132,131] := by sorry
theorem bit_cases_7_4_5 : bitExact 7 4 5 = [228,192,178,174,170,168] := by sorry
theorem bit_cases_7_4_6 : bitExact 7 4 6 = [246,219,212,207,204] := by sorry
theorem bit_cases_8_4_0 : bitExact 8 4 0 = [15,10,10,6,10,6,6,6,15,6,10,10,6,6,6,15,10,21] := by sorry
theorem bit_cases_8_4_1 : bitExact 8 4 1 = [42,34,34,28,28,34,28,34,28,28,24,24,34,28,34,42] := by sorry
theorem bit_cases_8_4_2 : bitExact 8 4 2 = [81,72,72,66,78,68,62,65,60,63,66,60,64,69,69,74] := by sorry
theorem bit_cases_8_4_3 : bitExact 8 4 3 = [132,124,120,122,112,108,108,110,106,106,108,108,110,114] := by sorry
theorem bit_cases_8_4_4 : bitExact 8 4 4 = [195,190,174,166,165,169,158,157,156,156,155,156,159] := by sorry
theorem bit_cases_8_4_5 : bitExact 8 4 5 = [270,234,230,220,212,210,208,206,204,204] := by sorry
theorem bit_cases_8_4_6 : bitExact 8 4 6 = [357,302,275,270,268,258,255,255,252] := by sorry
theorem bit_cases_8_4_7 : bitExact 8 4 7 = [378,334,316,310,304,300] := by sorry
theorem bit_cases_9_4_0 : bitExact 9 4 0 = [17,11,11,6,11,6,6,6,6,17,6,11,6,11,6,6,6,6,17,6,11,6,6,17] := by sorry
theorem bit_cases_9_4_1 : bitExact 9 4 1 = [48,38,38,30,38,30,30,38,30,38,30,30,30,24,24,38,24,30,38,30,24,38,48] := by sorry
theorem bit_cases_9_4_2 : bitExact 9 4 2 = [93,81,81,72,72,90,77,68,73,68,65,60,69,74,63,71,64,69,60,69,74,81,90] := by sorry
theorem bit_cases_9_4_3 : bitExact 9 4 3 = [152,140,140,132,142,128,120,122,116,126,118,120,114,116,120,116,118,122,126,132] := by sorry
theorem bit_cases_9_4_4 : bitExact 9 4 4 = [225,215,210,204,191,186,185,199,183,177,176,177,176,175,177,177,180,180,183] := by sorry
theorem bit_cases_9_4_5 : bitExact 9 4 5 = [312,306,276,266,264,262,248,246,244,244,240,238,238,240,238,240] := by sorry
theorem bit_cases_9_4_6 : bitExact 9 4 6 = [413,358,353,331,321,318,324,309,306,303,303,300,299,300] := by sorry
theorem bit_cases_9_4_7 : bitExact 9 4 7 = [528,450,406,400,388,376,372,370,366,362,360] := by sorry
theorem bit_cases_9_4_8 : bitExact 9 4 8 = [552,487,454,447,445,431,426,426,421] := by sorry
theorem bit_cases_10_4_0 : bitExact 10 4 0 = [19,12,12,6,12,6,12,6,6,6,6,19,6,12,6,12,6,12,6,6,6,6,19,6,6,12,12,6,6,6,19,12,27] := by sorry
theorem bit_cases_10_4_1 : bitExact 10 4 1 = [54,42,42,32,42,32,32,32,42,32,42,32,32,32,32,24,24,24,42,24,32,42,32,32,24,24,24,42,32,42,54] := by sorry
theorem bit_cases_10_4_2 : bitExact 10 4 2 = [105,90,90,78,90,78,78,102,86,74,81,74,70,70,62,75,82,66,78,66,68,75,66,60,75,82,66,78,87,87,96] := by sorry
theorem bit_cases_10_4_3 : bitExact 10 4 3 = [172,156,156,144,144,162,144,132,136,132,126,120,142,130,134,122,128,120,124,124,130,120,126,130,136,132,142,150] := by sorry
theorem bit_cases_10_4_4 : bitExact 10 4 4 = [255,240,240,230,234,216,206,207,200,229,208,197,198,192,192,195,196,197,192,192,195,198,195,198,201,206,213] := by sorry
theorem bit_cases_10_4_5 : bitExact 10 4 5 = [354,342,336,318,302,296,294,304,284,276,274,274,280,270,268,270,268,270,270,268,270,272,276] := by sorry
theorem bit_cases_10_4_6 : bitExact 10 4 6 = [469,462,414,402,399,387,370,367,364,380,358,352,349,348,349,346,348,344,345,345,346] := by sorry
theorem bit_cases_10_4_7 : bitExact 10 4 7 = [600,522,516,478,466,462,460,442,438,434,436,428,424,422,426,420,420] := by sorry
theorem bit_cases_10_4_8 : bitExact 10 4 8 = [747,642,577,570,544,530,525,535,514,509,504,504,499,496,495] := by sorry
theorem bit_cases_10_4_9 : bitExact 10 4 9 = [774,684,632,624,610,594,588,586,580,574,570] := by sorry
theorem bit_cases_11_4_0 : bitExact 11 4 0 = [21,13,13,6,13,6,13,6,6,6,6,6,6,21,6,13,6,13,6,6,13,6,6,6,6,6,21,6,6,13,6,13,6,6,6,6,6,21,6,13,6,6,21] := by sorry
theorem bit_cases_11_4_1 : bitExact 11 4 1 = [60,46,46,34,46,34,46,34,34,34,46,34,46,34,34,34,34,24,34,24,24,24,46,24,34,46,24,34,34,34,24,24,24,46,24,34,46,34,24,46,60] := by sorry
theorem bit_cases_11_4_2 : bitExact 11 4 2 = [117,99,99,84,99,84,84,84,114,95,80,89,80,75,80,75,64,64,81,90,69,85,69,72,81,72,69,60,60,81,90,60,69,85,72,81,60,81,90,101,114] := by sorry
theorem bit_cases_11_4_3 : bitExact 11 4 3 = [192,172,172,156,172,156,156,182,160,144,150,144,136,136,126,158,142,148,130,140,130,128,134,124,132,142,124,136,142,126,136,144,120,132,142,150,158,168] := by sorry
theorem bit_cases_11_4_4 : bitExact 11 4 4 = [285,265,265,250,250,264,241,226,229,226,217,210,259,233,217,220,207,211,202,205,216,219,207,211,202,205,208,213,205,208,211,213,221,228,228,235] := by sorry
theorem bit_cases_11_4_5 : bitExact 11 4 5 = [396,378,378,366,360,338,326,326,318,346,320,306,306,300,298,300,316,300,300,294,292,294,296,294,292,296,296,298,302,300,306,312] := by sorry
theorem bit_cases_11_4_6 : bitExact 11 4 6 = [525,511,504,470,451,444,441,443,419,409,406,405,436,407,394,391,393,389,390,391,388,389,385,386,387,390,387,388,391,396] := by sorry
theorem bit_cases_11_4_7 : bitExact 11 4 7 = [672,664,594,580,576,550,530,526,522,532,506,498,494,492,500,488,484,486,480,480,484,478,478,478,480] := by sorry
theorem bit_cases_11_4_8 : bitExact 11 4 8 = [837,732,725,667,653,648,634,613,608,603,625,597,587,582,579,582,577,579,571,570,570,569] := by sorry
theorem bit_cases_11_4_9 : bitExact 11 4 9 = [1020,884,794,786,742,726,720,720,696,690,684,688,676,670,666,672,662,660] := by sorry
theorem bit_cases_11_4_10 : bitExact 11 4 10 = [1050,931,856,847,817,799,792,806,779,772,765,765,758,753,750] := by sorry
theorem bit_cases_12_4_1 : bitExact 12 4 1 = [66,50,50,36,50,36,50,36,36,36,36,36,50,36,50,36,36,36,36,24,36,36,24,24,24,24,50,24,36,50,24,36,36,36,36,24,24,24,24,50,24,24,36,50,36,36,24,24,24,50,36,50,66] := by sorry
theorem bit_cases_13_4_1 : bitExact 13 4 1 = [72,54,54,38,54,38,54,38,38,54,38,38,38,38,54,38,54,38,38,38,38,24,38,38,24,38,24,24,24,24,54,24,38,54,24,38,38,24,38,38,24,38,24,24,24,24,54,24,24,38,54,24,38,38,38,24,24,24,24,54,24,38,54,38,24,54,72] := by sorry
theorem bit_cases_14_4_1 : bitExact 14 4 1 = [78,58,58,40,58,40,58,40,40,58,40,40,40,40,40,40,58,40,58,40,40,40,40,24,40,40,24,40,40,24,24,24,24,24,24,58,24,40,58,24,40,40,24,40,40,24,40,40,24,24,24,24,24,58,24,24,40,58,24,24,40,40,40,40,24,24,24,24,24,58,24,24,40,58,40,40,24,24,24,58,40,58,78] := by sorry
theorem bit_cases_15_4_1 : bitExact 15 4 1 = [84,62,62,42,62,42,62,42,42,62,42,42,62,42,42,42,42,42,42,62,42,62,42,42,42,42,24,42,42,24,42,42,24,24,42,24,24,24,24,24,62,24,42,62,24,42,42,24,42,42,24,24,42,42,24,42,24,24,24,24,24,62,24,24,42,62,24,24,42,42,24,42,42,24,42,24,24,24,24,24,62,24,24,24,42,62,24,42,42,42,24,24,24,24,62,24,42,62,42,24,62,84] := by sorry
theorem bit_cases_16_4_1 : bitExact 16 4 1 = [90,66,66,44,66,44,66,44,44,66,44,44,66,44,44,44,44,44,44,44,44,66,44,66,44,44,44,44,24,44,44,24,44,44,24,24,44,44,24,24,24,24,24,24,24,66,24,44,66,24,44,44,24,44,44,24,24,44,44,24,44,44,24,24,24,24,24,24,24,66,24,24,44,66,24,24,44,44,24,24,44,44,24,44,44,24,24,24,24,24,24,66,24,24,24,44,66,24,24,44,44,44,44,24,24,24,24,24,24,66,24,24,44,66,44,44,24,24,24,66,44,66,90] := by sorry
theorem bit_keys_5 : bitKeySizes 5 = [(2,1,1),(3,0,1),(3,1,1),(3,2,1),(4,0,2),(4,1,3),(4,2,3),(4,3,3),(5,0,5),(5,1,6),(5,2,6),(5,3,6),(5,4,6),(6,0,9),(6,1,11),(6,2,11),(6,3,12),(6,4,11),(6,5,11),(7,0,16),(7,1,18),(7,2,19),(7,3,20),(7,4,20),(7,5,19),(7,6,18),(8,0,25),(8,1,29),(8,2,30),(8,3,32),(8,4,32),(8,5,32),(8,6,30),(8,7,29),(9,1,43),(10,1,63)] := by sorry
theorem bit_cases_2_5_1 : bitExact 2 5 1 = [10] := by sorry
theorem bit_cases_3_5_0 : bitExact 3 5 0 = [12] := by sorry
theorem bit_cases_3_5_1 : bitExact 3 5 1 = [31] := by sorry
theorem bit_cases_3_5_2 : bitExact 3 5 2 = [49] := by sorry
theorem bit_cases_4_5_0 : bitExact 4 5 0 = [18,18] := by sorry
theorem bit_cases_4_5_1 : bitExact 4 5 1 = [64,56,60] := by sorry
theorem bit_cases_4_5_2 : bitExact 4 5 2 = [108,102,100] := by sorry
theorem bit_cases_4_5_3 : bitExact 4 5 3 = [160,148,140] := by sorry
theorem bit_cases_5_5_0 : bitExact 5 5 0 = [24,22,22,24,24] := by sorry
theorem bit_cases_5_5_1 : bitExact 5 5 1 = [109,85,78,78,85,84] := by sorry
theorem bit_cases_5_5_2 : bitExact 5 5 2 = [191,174,167,168,156,163] := by sorry
theorem bit_cases_5_5_3 : bitExact 5 5 3 = [291,274,261,258,248,247] := by sorry
theorem bit_cases_5_5_4 : bitExact 5 5 4 = [409,363,348,346,333,326] := by sorry
theorem bit_cases_6_5_0 : bitExact 6 5 0 = [30,26,26,24,24,26,30,36,24] := by sorry
theorem bit_cases_6_5_1 : bitExact 6 5 1 = [166,118,114,98,98,114,104,138,96,102,102] := by sorry
theorem bit_cases_6_5_2 : bitExact 6 5 2 = [298,252,234,244,230,230,246,210,232,218,234] := by sorry
theorem bit_cases_6_5_3 : bitExact 6 5 3 = [462,432,440,396,390,393,388,380,360,366,366,370] := by sorry
theorem bit_cases_6_5_4 : bitExact 6 5 4 = [658,598,574,556,546,574,530,526,516,514,506] := by sorry
theorem bit_cases_6_5_5 : bitExact 6 5 5 = [886,772,742,716,702,716,694,672,662,654,646] := by sorry
theorem bit_cases_7_5_0 : bitExact 7 5 0 = [36,30,30,30,26,24,26,30,26,30,36,24,36,24,30,24] := by sorry
theorem bit_cases_7_5_1 : bitExact 7 5 1 = [235,155,147,118,114,118,147,114,125,114,114,155,108,120,118,114,120,120] := by sorry
theorem bit_cases_7_5_2 : bitExact 7 5 2 = [429,342,336,296,333,297,302,282,282,302,336,264,313,256,273,258,264,283,288] := by sorry
theorem bit_cases_7_5_3 : bitExact 7 5 3 = [673,597,564,646,555,532,519,529,518,531,558,536,480,503,474,462,479,492,468,493] := by sorry
theorem bit_cases_7_5_4 : bitExact 7 5 4 = [967,920,893,821,804,800,791,774,780,862,767,734,735,719,724,717,726,696,704,715] := by sorry
theorem bit_cases_7_5_5 : bitExact 7 5 5 = [1311,1170,1131,1133,1065,1044,1050,1029,1096,1026,1015,999,976,969,960,951,946,939,938] := by sorry
theorem bit_cases_7_5_6 : bitExact 7 5 6 = [1705,1477,1383,1342,1309,1284,1348,1313,1311,1243,1226,1218,1203,1212,1189,1176,1161,1150] := by sorry
theorem bit_cases_8_5_0 : bitExact 8 5 0 = [42,34,34,34,28,28,24,28,34,28,28,34,28,24,34,42,24,42,24,34,28,42,42,28,24] := by sorry
theorem bit_cases_8_5_1 : bitExact 8 5 1 = [316,196,184,138,184,130,126,138,184,130,150,144,124,126,124,184,160,240,120,138,116,130,126,124,132,130,138,156,120] := by sorry
theorem bit_cases_8_5_2 : bitExact 8 5 2 = [584,444,432,362,356,434,370,382,364,340,318,330,374,342,382,438,318,406,298,332,326,294,294,304,336,320,384,312,324,324] := by sorry
theorem bit_cases_8_5_3 : bitExact 8 5 3 = [924,786,778,706,892,738,682,668,636,679,668,654,652,684,684,716,716,608,660,596,590,558,560,604,578,590,630,552,558,610,590,624] := by sorry
theorem bit_cases_8_5_4 : bitExact 8 5 4 = [1336,1222,1170,1248,1108,1074,1042,1084,1040,1010,1018,1044,1026,1050,1210,1044,958,978,930,942,966,914,918,924,933,940,876,914,882,912,924,940] := by sorry
theorem bit_cases_8_5_5 : bitExact 8 5 5 = [1820,1752,1652,1544,1512,1608,1468,1451,1416,1434,1400,1400,1416,1560,1418,1368,1360,1386,1312,1312,1294,1302,1288,1290,1284,1288,1248,1250,1264,1242,1258,1256] := by sorry
theorem bit_cases_8_5_6 : bitExact 8 5 6 = [2376,2104,2046,1992,1890,1854,1852,1828,1790,1782,1942,1838,1816,1896,1754,1718,1702,1690,1678,1658,1656,1716,1646,1634,1624,1620,1602,1604,1584,1588] := by sorry
theorem bit_cases_8_5_7 : bitExact 8 5 7 = [3004,2604,2400,2340,2344,2236,2196,2205,2164,2356,2304,2248,2148,2120,2106,2068,2044,2022,2202,2060,2028,2006,1992,1972,1954,1944,1960,1926,1918] := by sorry
theorem bit_cases_9_5_1 : bitExact 9 5 1 = [409,241,225,158,225,146,146,138,158,225,146,177,146,167,138,130,138,138,225,130,177,150,150,241,132,156,124,146,138,138,130,132,120,138,138,138,146,156,144,168,120,138,120] := by sorry
theorem bit_cases_10_5_1 : bitExact 10 5 1 = [514,290,270,178,270,162,270,162,150,150,178,270,162,206,162,192,152,192,140,132,150,152,270,150,140,206,192,152,132,152,270,224,366,144,174,132,162,150,132,150,140,132,132,124,152,150,140,140,150,152,144,162,174,120,144,174,120,178,140,174,174,132,120] := by sorry
theorem bit_keys_6 : bitKeySizes 6 = [(3,0,1),(3,1,1),(3,2,1),(4,0,2),(4,1,2),(4,2,3),(4,3,3),(5,0,4),(5,1,5),(5,2,7),(5,3,7),(5,4,8),(6,1,10),(7,1,19),(8,1,32),(9,1,52),(10,1,81)] := by sorry
theorem bit_cases_3_6_0 : bitExact 3 6 0 = [30] := by sorry
theorem bit_cases_3_6_1 : bitExact 3 6 1 = [80] := by sorry
theorem bit_cases_3_6_2 : bitExact 3 6 2 = [133] := by sorry
theorem bit_cases_4_6_0 : bitExact 4 6 0 = [60,54] := by sorry
theorem bit_cases_4_6_1 : bitExact 4 6 1 = [188,180] := by sorry
theorem bit_cases_4_6_2 : bitExact 4 6 2 = [397,356,350] := by sorry
theorem bit_cases_4_6_3 : bitExact 4 6 3 = [554,520,500] := by sorry
theorem bit_cases_5_6_0 : bitExact 5 6 0 = [84,78,78,78] := by sorry
theorem bit_cases_5_6_1 : bitExact 5 6 1 = [344,314,306,306,300] := by sorry
theorem bit_cases_5_6_2 : bitExact 5 6 2 = [889,717,672,666,671,650,630] := by sorry
theorem bit_cases_5_6_3 : bitExact 5 6 3 = [1287,1182,1125,1100,1060,1059,1020] := by sorry
theorem bit_cases_5_6_4 : bitExact 5 6 4 = [1739,1655,1569,1528,1499,1467,1430,1415] := by sorry
theorem bit_cases_6_6_1 : bitExact 6 6 1 = [548,464,456,432,432,428,456,456,408,420] := by sorry
theorem bit_cases_7_6_1 : bitExact 7 6 1 = [800,638,630,626,564,540,554,568,534,568,630,528,564,504,534,516,600,516,504] := by sorry
theorem bit_cases_8_6_1 : bitExact 8 6 1 = [1100,836,828,812,708,696,636,684,724,672,648,708,652,612,724,828,612,696,600,652,612,696,708,620,600,600,672,588,612,600,576,660] := by sorry
theorem bit_cases_9_6_1 : bitExact 9 6 1 = [1448,1058,1050,1022,864,1022,840,732,720,822,896,798,774,868,758,758,696,786,688,868,778,896,1050,696,840,696,684,758,706,664,758,714,774,668,774,708,972,714,660,648,768,660,732,660,660,696,720,668,648,648,660,780] := by sorry
theorem bit_cases_10_6_1 : bitExact 10 6 1 = [1844,1304,1296,1256,1032,1256,996,828,996,804,792,968,1084,932,908,1044,932,880,880,860,756,908,772,1044,752,880,1044,912,780,1084,1296,780,996,792,756,880,808,860,724,860,788,744,788,880,732,808,804,996,996,844,744,1032,732,912,788,720,720,696,864,732,684,804,720,720,696,732,792,780,752,708,772,732,720,864,720,792,688,732,720,732,828] := by sorry
theorem bit_keys_7 : bitKeySizes 7 = [(3,1,1),(4,1,2),(5,1,4),(6,1,9),(7,1,17),(8,1,31)] := by sorry
theorem bit_cases_3_7_1 : bitExact 3 7 1 = [210] := by sorry
theorem bit_cases_4_7_1 : bitExact 4 7 1 = [660,600] := by sorry
theorem bit_cases_5_7_1 : bitExact 5 7 1 = [1320,1230,1192,1158] := by sorry
theorem bit_cases_6_7_1 : bitExact 6 7 1 = [2220,2100,2076,1924,1980,1926,1860,1800,1980] := by sorry
theorem bit_cases_7_7_1 : bitExact 7 7 1 = [3360,3210,2976,2800,2692,2772,2814,2664,2586,2680,2778,2772,2526,2472,2520,2490,2700] := by sorry
theorem bit_cases_8_7_1 : bitExact 8 7 1 = [4740,4560,4020,3820,3972,3532,3636,3528,3612,3510,3420,3360,3382,3618,3618,3660,3456,3450,3168,3366,3208,3168,3240,3720,3144,3336,3024,3240,3240,3180,3096] := by sorry
theorem bit_keys_8 : bitKeySizes 8 = [(4,1,1),(5,1,3),(6,1,6)] := by sorry
theorem bit_cases_4_8_1 : bitExact 4 8 1 = [2100] := by sorry
theorem bit_cases_5_8_1 : bitExact 5 8 1 = [5880,4980,4740] := by sorry
theorem bit_cases_6_8_1 : bitExact 6 8 1 = [10560,9300,9080,8780,8412,8460] := by sorry
theorem bit_unique_count :
    ((List.range' 3 6).map (fun r => ((bitKeySizes r).map (fun t => t.2.2)).sum)).sum =
      2540 ∧ 1677+1117 = 2540+254 := by sorry
end Circle
