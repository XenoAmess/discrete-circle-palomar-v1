module
public import Std
@[expose] public section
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
def higherPairs (n : Nat) : Nat → List Nat → Prop
  | 0,xs => ∃ p q : List Nat, xs.Perm (p++q) ∧ p≠[] ∧ q≠[] ∧ p.sum+n=q.sum
  | j+1,xs => ∃ p q t : List Nat, xs.Perm (p++(q++t)) ∧
    p≠[] ∧ q≠[] ∧ p.sum=q.sum ∧ higherPairs n j t
def higherTriple (n : Nat) (xs : List Nat) :=
  ∃ p q t : List Nat, xs.Perm (p++(q++t)) ∧ p.sum=1 ∧ q.sum=n ∧ t.sum=n
def higherCuts : List Nat → List (List Nat × List Nat)
  | [] => [([],[])]
  | a::xs => (higherCuts xs).flatMap fun (p,q) => [(a::p,q),(p,a::q)]
def higherTripleTest (n : Nat) (xs : List Nat) :=
  (higherCuts xs).any fun (p,u) => p.sum == 1 &&
    (higherCuts u).any fun (q,t) => q.sum == n && t.sum == n
def higherRaw (n : Nat) : Nat → List Nat → Nat
  | 0,xs => ((higherCuts xs).map fun (p,q) =>
      if p≠[] ∧ q≠[] ∧ p.sum+n=q.sum then tabFac p.length * tabFac q.length else 0).sum
  | j+1,xs => ((higherCuts xs).map fun (p,u) =>
      if p.length=1 then ((higherCuts u).map fun (q,t) =>
        if q≠[] ∧ q.sum=p.sum then (if q.length=1 then 1 else 2) * tabFac q.length *
          higherRaw n j t else 0).sum else 0).sum
def higherRow (n : Nat) (a : List Nat) : Option Nat :=
  if higherTripleTest n a then none
  else if a.length < 6 then some 0 else some (higherRaw n 2 ((n-1)::a))
def higherBlock (n r : Nat) :=
  (tabLengths n r 1 (2*n+1)).map (higherRow n)
theorem higher_cut_ok {xs p q : List Nat} (h : (p,q) ∈ higherCuts xs) :
    xs.Perm (p++q) := by sorry
theorem higher_cut_full {xs p q : List Nat} (h : xs.Perm (p++q)) :
    ∃ b c, (b,c) ∈ higherCuts xs ∧ b.Perm p ∧ c.Perm q := by sorry
theorem higher_sum {p q : List Nat} (h : p.Perm q) : p.sum=q.sum := by sorry
theorem higher_cut3 {xs p q t : List Nat} (h : xs.Perm (p++(q++t))) :
    ∃ b u c v, (b,u) ∈ higherCuts xs ∧ (c,v) ∈ higherCuts u ∧
      b.Perm p ∧ c.Perm q ∧ v.Perm t := by sorry
theorem higher_triple (n : Nat) (xs : List Nat) :
    higherTripleTest n xs = true ↔ higherTriple n xs := by sorry
theorem higher_low {n j : Nat} {xs : List Nat} (h : higherPairs n j xs)
    (small : ∀ x ∈ xs, x < n) : 2*j + 3 ≤ xs.length := by sorry
theorem higher_perm {n j : Nat} {xs ys : List Nat} (h : higherPairs n j xs)
    (e : ys.Perm xs) : higherPairs n j ys := by sorry
theorem higher_single {n j : Nat} {xs : List Nat} (h : higherPairs n (j+1) xs)
    (small : ∀ x ∈ xs, x < n) (lim : xs.length ≤ 2*(j+1)+4) :
    ∃ p q t : List Nat, xs.Perm (p++(q++t)) ∧ p.length=1 ∧ q≠[] ∧
      p.sum=q.sum ∧ higherPairs n j t := by sorry
theorem higher_pos_map {α : Type} (xs : List α) (f : α → Nat) :
    0 < (xs.map f).sum ↔ ∃ x ∈ xs, 0 < f x := by sorry
theorem higher_fac (k : Nat) : 0 < tabFac k := by sorry
theorem higher_raw_iff (n j : Nat) (xs : List Nat) (small : ∀ x ∈ xs, x<n)
    (lim : xs.length ≤ 2*j+4) : 0 < higherRaw n j xs ↔ higherPairs n j xs := by sorry
theorem higher_triple_augmented (n : Nat) (xs : List Nat) (hn : 0<n) :
    higherTriple n xs ↔ ∃ p q t : List Nat,
      ((n-1)::xs).Perm (((n-1)::p)++(q++t)) ∧
      ((n-1)::p).sum=n ∧ q.sum=n ∧ t.sum=n := by sorry
theorem higher_none (n : Nat) (a : List Nat) :
    higherRow n a = none ↔ higherTriple n a := by sorry
theorem higher_positive {n v : Nat} {a : List Nat} (hn : 0<n) (hs : ∀ x ∈ a, x<n)
    (ha : a.length ≤ 7) (hv : higherRow n a = some v) :
    ¬higherTriple n a ∧
    (0<v ↔ higherPairs n 2 ((n-1)::a)) ∧
    (∀ j, 3 ≤ j → ¬higherPairs n j ((n-1)::a)) := by sorry
def higherMax (r : Nat) := [0,0,0,16,16,10,10,8,6][r]?.getD 0
def higherRank (r : Nat) :=
  (List.range' 2 (higherMax r - 1)).flatMap fun n => higherBlock n r
def higherStats (rows : List (Option Nat)) :=
  let eligible := rows.filterMap id
  (rows.length, eligible.length, (eligible.filter (0 < ·)).length)
def higherPlus : Nat × Nat × Nat → Nat × Nat × Nat → Nat × Nat × Nat
  | (i,j,k),(a,b,c) => (i+a,j+b,k+c)
theorem higher_cat (k : Nat) (f : List Nat → Option Nat) (xs : List (List Nat))
    (u v : List (Option Nat)) (a : ((xs.take k).map f) = u) (b : ((xs.drop k).map f) = v) :
    xs.map f = u++v := by sorry
theorem higher_block_2_3 : higherBlock 2 3 = [] := by sorry
theorem higher_block_3_3 : higherBlock 3 3 = [] := by sorry
theorem higher_block_4_3 : higherBlock 4 3 = [some 0] := by sorry
theorem higher_block_5_3 : higherBlock 5 3 = [some 0] := by sorry
theorem higher_block_6_3 : higherBlock 6 3 = [some 0,some 0] := by sorry
theorem higher_block_7_3 : higherBlock 7 3 = [some 0,some 0,some 0] := by sorry
theorem higher_block_8_3 : higherBlock 8 3 = [some 0,some 0,some 0,some 0] := by sorry
theorem higher_block_9_3 : higherBlock 9 3 = [some 0,some 0,some 0,some 0,some 0] := by sorry
theorem higher_block_10_3 : higherBlock 10 3 = [some 0,some 0,some 0,some 0,some 0,some 0,some 0] := by sorry
theorem higher_block_11_3 : higherBlock 11 3 = [some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0] := by sorry
theorem higher_block_12_3 : higherBlock 12 3 = [some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0] := by sorry
theorem higher_block_13_3 : higherBlock 13 3 = [some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0] := by sorry
theorem higher_block_14_3 : higherBlock 14 3 = [some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0] := by sorry
theorem higher_block_15_3 : higherBlock 15 3 = [some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0] := by sorry
theorem higher_block_16_3 : higherBlock 16 3 = [some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0] := by sorry
theorem higher_rank_3 : higherStats (higherRank 3) = (102, 102, 0) := by sorry
theorem higher_block_2_4 : higherBlock 2 4 = [] := by sorry
theorem higher_block_3_4 : higherBlock 3 4 = [some 0] := by sorry
theorem higher_block_4_4 : higherBlock 4 4 = [some 0,some 0] := by sorry
theorem higher_block_5_4 : higherBlock 5 4 = [some 0,some 0,some 0,some 0] := by sorry
theorem higher_block_6_4 : higherBlock 6 4 = [some 0,some 0,some 0,some 0,some 0,some 0,some 0] := by sorry
theorem higher_block_7_4 : higherBlock 7 4 = [some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0] := by sorry
theorem higher_block_8_4 : higherBlock 8 4 = [some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0] := by sorry
theorem higher_block_9_4 : higherBlock 9 4 = [some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0] := by sorry
theorem higher_block_10_4 : higherBlock 10 4 = [some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0] := by sorry
theorem higher_block_11_4 : higherBlock 11 4 = [some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0] := by sorry
theorem higher_block_12_4 : higherBlock 12 4 = [some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0] := by sorry
theorem higher_block_13_4 : higherBlock 13 4 = [some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0] := by sorry
theorem higher_block_14_4 : higherBlock 14 4 = [some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0] := by sorry
theorem higher_block_15_4 : higherBlock 15 4 = [some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0] := by sorry
theorem higher_block_16_4 : higherBlock 16 4 = [some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0] := by sorry
theorem higher_rank_4 : higherStats (higherRank 4) = (564, 564, 0) := by sorry
theorem higher_block_2_5 : higherBlock 2 5 = [none] := by sorry
theorem higher_block_3_5 : higherBlock 3 5 = [none] := by sorry
theorem higher_block_4_5 : higherBlock 4 5 = [none,none,none] := by sorry
theorem higher_block_5_5 : higherBlock 5 5 = [none,none,some 0,some 0,none,some 0] := by sorry
theorem higher_block_6_5 : higherBlock 6 5 = [none,none,none,some 0,some 0,none,none,none,some 0,some 0,some 0] := by sorry
theorem higher_block_7_5 : higherBlock 7 5 = [none,none,none,some 0,some 0,some 0,none,some 0,none,some 0,some 0,none,some 0,some 0,some 0,some 0,some 0,some 0] := by sorry
theorem higher_block_8_5 : higherBlock 8 5 = [none,none,none,some 0,none,some 0,some 0,some 0,none,some 0,none,none,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0] := by sorry
theorem higher_block_9_5 : higherBlock 9 5 = [none,none,none,some 0,none,some 0,some 0,some 0,some 0,none,some 0,none,some 0,none,some 0,some 0,some 0,some 0,none,some 0,none,some 0,some 0,none,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0] := by sorry
theorem higher_block_10_5 : higherBlock 10 5 = [none,none,none,some 0,none,some 0,none,some 0,some 0,some 0,some 0,none,some 0,none,some 0,none,some 0,none,some 0,some 0,some 0,some 0,none,some 0,some 0,none,none,some 0,some 0,some 0,none,none,none,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0,some 0] := by sorry
theorem higher_rank_5 : higherStats (higherRank 5) = (175, 120, 0) := by sorry
theorem higher_block_2_6 : higherBlock 2 6 = [] := by sorry
theorem higher_block_3_6 : higherBlock 3 6 = [none] := by sorry
theorem higher_block_4_6 : higherBlock 4 6 = [none,none] := by sorry
theorem higher_block_5_6 : higherBlock 5 6 = [none,none,none,none,some 240] := by sorry
theorem higher_block_6_6 : higherBlock 6 6 = [none,none,none,none,none,none,none,none,none,some 240] := by sorry
theorem higher_block_7_6 : higherBlock 7 6 = [none,none,none,none,none,some 0,none,none,none,none,none,some 0,none,some 48,none,some 48,some 0,some 48,some 144] := by sorry
theorem higher_block_8_6 : higherBlock 8 6 = [none,none,none,none,none,none,some 0,none,none,none,none,none,none,some 0,none,none,some 0,none,some 48,none,none,none,none,none,some 0,some 0,some 0,some 48,some 0,some 48,some 48,some 240] := by sorry
theorem higher_block_9_6 : higherBlock 9 6 = [none,none,none,none,none,none,none,some 0,some 0,none,none,none,none,none,none,none,some 0,none,some 0,none,none,none,none,some 0,none,some 48,some 0,none,none,some 0,none,none,none,some 16,none,some 48,none,none,some 0,some 0,some 0,some 48,some 0,some 0,some 48,some 0,some 0,some 16,some 48,some 0,some 48,some 240] := by sorry
theorem higher_block_10_6 : higherBlock 10 6 = [none,none,none,none,none,none,none,some 0,none,some 0,some 0,none,none,none,none,none,none,none,none,none,some 0,none,some 0,none,some 0,none,none,none,some 0,none,none,some 0,none,some 48,some 0,none,none,none,some 0,none,none,some 0,none,none,some 16,none,none,none,none,none,some 0,none,some 0,none,none,some 0,some 0,some 0,some 0,some 48,some 0,some 0,some 0,some 48,some 0,some 0,some 0,some 0,some 0,some 16,some 0,some 16,some 48,some 0,some 0,some 48,some 0,some 48,some 0,some 48,some 144] := by sorry
theorem higher_rank_6 : higherStats (higherRank 6) = (202, 86, 31) := by sorry
theorem higher_block_2_7 : higherBlock 2 7 = [] := by sorry
theorem higher_block_3_7 : higherBlock 3 7 = [none] := by sorry
theorem higher_block_4_7 : higherBlock 4 7 = [none,none] := by sorry
theorem higher_block_5_7 : higherBlock 5 7 = [none,none,none,none] := by sorry
theorem higher_block_6_7 : higherBlock 6 7 = [none,none,none,none,none,none,none,none,none] := by sorry
theorem higher_block_7_7 : higherBlock 7 7 = [none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 1440,none,some 2160] := by sorry
theorem higher_block_8_7 : higherBlock 8 7 = [none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 480,none,none,none,none,none,some 1440,some 1680,some 864] := by sorry
theorem higher_rank_7 : higherStats (higherRank 7) = (64, 6, 6) := by sorry
theorem higher_block_2_8 : higherBlock 2 8 = [] := by sorry
theorem higher_block_3_8 : higherBlock 3 8 = [] := by sorry
theorem higher_block_4_8 : higherBlock 4 8 = [none] := by sorry
theorem higher_block_5_8 : higherBlock 5 8 = [none,none,none] := by sorry
theorem higher_block_6_8 : higherBlock 6 8 = [none,none,none,none,none,none] := by sorry
theorem higher_rank_8 : higherStats (higherRank 8) = (10, 0, 0) := by sorry
theorem higher_totals :
    (((List.range' 3 6).map (fun r => higherStats (higherRank r))).foldl
      higherPlus (0,0,0)) = (1117,878,37) := by sorry
theorem higher_eight (n : Nat) (hn : 2≤n) (hm : n ≤ higherMax 8)
    (a : List Nat) (ha : a ∈ tabLengths n 8 1 (2*n+1)) :
    higherRow n a = none := by sorry
theorem higher_entry (n r v : Nat) (a : List Nat) (hn : 2≤n)
    (hm : n ≤ higherMax r) (hr : 3≤r ∧ r≤8)
    (ha : a ∈ tabLengths n r 1 (2*n+1)) (hv : higherRow n a = some v) :
    ¬higherTriple n a ∧
    (0<v ↔ ∃ j, 2 ≤ j ∧ higherPairs n j ((n-1)::a)) ∧
    (∀ j, 3 ≤ j → ¬higherPairs n j ((n-1)::a)) := by sorry
theorem higher_any_triple (n : Nat) (xs : List Nat) (hn : 0<n) :
    higherTriple n xs ↔ ∃ p q t : List Nat,
      ((n-1)::xs).Perm (p++(q++t)) ∧ p.sum=n ∧ q.sum=n ∧ t.sum=n := by sorry
theorem higher_origins {n r : Nat} {a : List Nat}
    (hm : a ∈ tabLengths n r 1 (2*n+1)) :
    (higherBlock n r)[(tabLengths n r 1 (2*n+1)).idxOf a]? = some (higherRow n a) := by sorry
end Circle
