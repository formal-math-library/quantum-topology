import Canon.Published3.Cluster.WallCrossing
import Canon.Cluster.Scattering.Consistent.Sanity
import Canon.Lemmas.Links3.Cluster.PlaneWalls
import Canon.Lemmas.Links3.Cluster.WallCrossing

/-!
# Tests for wall crossings and their products

* A wall crossing respects the products of monomials of the quantum torus, crossing back is the
  inverse, and for the quantum parameter `1` a monomial of height `s` is multiplied by `f ^ s`.
* In type `A₂` the image of `z ^ (2, 0)` has the quantum integer `[2]` as a coefficient, so that the
  crossings for two quantum parameters differ.
* The product of a list of crossings is the path-ordered product along a path with these crossings.
  In type `A₂` the pentagon identity holds, and the two initial walls do not commute.
* The product of the functions of the walls through a point is `1` off the support, and its terms
  of degree at most `N` do not change when the order grows.
-/

namespace Published3.Cluster.WallCrossingSanity

open Matrix _root_.Cluster _root_.Cluster.WallSanity _root_.Cluster.DiagramSanity
open _root_.Cluster.ConsistentSanity

section Automorphism

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
variable {k : Type*} [CommRing k]

/-- For the quantum parameter `1`, a monomial of height `s ≥ 0` that crosses the wall towards its
negative side is multiplied by the power `f ^ s` of the wall function. -/
theorem coeff_wallAutomorphism_one (W : Wall B k) {m : ι → ℤ} {s : ℕ}
    (hs : wallHeight W.normal m = s) (j : ℕ) :
    MvPowerSeries.coeff (j • W.normal) (wallAutomorphism W 1 (-1) m) =
      PowerSeries.coeff j (W.series ^ s) := by
  rw [wallAutomorphism, W.coeff_crossing_nsmul, hs, crossingSeries_of_ne, wallFactor_one_units]
  · simp
  · intro h
    have h1 := sign_eq_neg_one_iff.1 h.symm
    omega

/-- The image of `z ^ m` only has terms `z ^ (m + j • p*(n))`. -/
theorem coeff_wallAutomorphism_eq_zero (W : Wall B k) (q : kˣ) (σ : SignType) (m : ι → ℤ)
    {ν : ex →₀ ℕ} (hν : ∀ j : ℕ, ν ≠ j • W.normal) :
    MvPowerSeries.coeff ν (wallAutomorphism W q σ m) = 0 :=
  W.coeff_crossing_eq_zero q σ m hν

/-- The monomials on the hyperplane of the wall are fixed. -/
theorem wallAutomorphism_of_wallHeight_eq_zero (W : Wall B k) (q : kˣ) (σ : SignType) {m : ι → ℤ}
    (h : wallHeight W.normal m = 0) : wallAutomorphism W q σ m = 1 :=
  crossing_of_wallHeight_eq_zero W q σ h

/-- Crossing a wall and crossing it back is the identity. -/
theorem crossingComp_wallAutomorphism_neg (W : Wall B k) (q : kˣ) {σ : SignType} (hσ : σ ≠ 0) :
    crossingComp B (wallAutomorphism W q (-σ)) (wallAutomorphism W q σ) = fun _ => 1 :=
  W.crossingComp_crossing_neg q hσ

/-- **A wall crossing is a homomorphism.** The image of `z ^ (m + m')` is the product of the images
of `z ^ m` and `z ^ m'` in the quantum torus, where the terms `z ^ (m + a • p*(n))` and
`z ^ (m' + b • p*(n))` have the product
`q ^ (b ⟨n, m⟩ - a ⟨n, m'⟩) • z ^ (m + m' + (a + b) • p*(n))` up to the factor of `z ^ m * z ^ m'`.
-/
theorem coeff_wallAutomorphism_add (W : Wall B k) (q : kˣ) {σ : SignType} (hσ : σ ≠ 0)
    (m m' : ι → ℤ) (j : ℕ) :
    MvPowerSeries.coeff (j • W.normal) (wallAutomorphism W q σ (m + m')) =
      ∑ p ∈ Finset.antidiagonal j,
        ((q ^ ((p.2 : ℤ) * wallHeight W.normal m - p.1 * wallHeight W.normal m') : kˣ) : k) *
          (MvPowerSeries.coeff (p.1 • W.normal) (wallAutomorphism W q σ m) *
            MvPowerSeries.coeff (p.2 • W.normal) (wallAutomorphism W q σ m')) := by
  have hadd : wallHeight W.normal (m + m') = wallHeight W.normal m + wallHeight W.normal m' := by
    simp [wallHeight, add_dotProduct]
  simp only [wallAutomorphism, W.coeff_crossing_nsmul]
  rw [hadd, crossingSeries_add q W.series_constantCoeff _ _ hσ, PowerSeries.coeff_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [PowerSeries.coeff_rescale, ← Units.val_pow_eq_pow_val]
  have e : q ^ ((j : ℤ) * (wallHeight W.normal m + wallHeight W.normal m')) *
      (q ^ (-(2 * wallHeight W.normal m'))) ^ p.1 =
      q ^ ((p.2 : ℤ) * wallHeight W.normal m - p.1 * wallHeight W.normal m') *
        (q ^ ((p.1 : ℤ) * wallHeight W.normal m) * q ^ ((p.2 : ℤ) * wallHeight W.normal m')) := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add, ← zpow_add, ← zpow_add, ← hp]
    congr 1
    push_cast
    ring
  have e' := congrArg (Units.val (α := k)) e
  simp only [Units.val_mul] at e'
  linear_combination
    (PowerSeries.coeff p.1 (crossingSeries q W.series (wallHeight W.normal m) σ) *
      PowerSeries.coeff p.2 (crossingSeries q W.series (wallHeight W.normal m') σ)) * e'

end Automorphism

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
variable {k : Type*} [CommRing k]

/-- The product of no crossing is the identity. -/
theorem crossingProduct_nil (q : kˣ) :
    crossingProduct q ([] : List (Wall B k × SignType)) = fun _ => 1 :=
  rfl

/-- The product of the crossings of `l` and then those of `l'`. -/
theorem crossingProduct_append (q : kˣ) (l l' : List (Wall B k × SignType)) :
    crossingProduct q (l ++ l') = crossingComp B (crossingProduct q l') (crossingProduct q l) := by
  induction l' using List.reverseRecOn with
  | nil => rw [List.append_nil, crossingProduct_nil, crossingComp_one_left]
  | append_singleton l' x ih =>
    have h : ∀ l : List (Wall B k × SignType), crossingProduct q (l ++ [x]) =
        crossingComp B (wallAutomorphism x.1 q x.2) (crossingProduct q l) := fun l => by
      rw [crossingProduct, List.foldl_append]
      rfl
    rw [← List.append_assoc, h, ih, h, Cluster.crossingComp_assoc]

/-- The product of one crossing is its wall-crossing automorphism. -/
theorem crossingProduct_singleton (q : kˣ) (x : Wall B k × SignType) :
    crossingProduct q [x] = wallAutomorphism x.1 q x.2 :=
  crossingComp_one_right _

/-- The first crossing of a list is applied first. -/
theorem crossingProduct_cons (q : kˣ) (x : Wall B k × SignType) (l : List (Wall B k × SignType)) :
    crossingProduct q (x :: l) =
      crossingComp B (crossingProduct q l) (wallAutomorphism x.1 q x.2) := by
  rw [← List.singleton_append, crossingProduct_append, crossingProduct_singleton]

/-- The path-ordered product along a path `γ`, by which the library says what a consistent diagram
is, is the product of the crossings of `γ`, each with the sign of the velocity on its normal. -/
theorem pathOrderedProduct_eq_crossingProduct (q : kˣ) (γ : ℝ → ι → ℝ)
    (l : List (ℝ × Wall B k)) :
    pathOrderedProduct q γ l = crossingProduct q (l.map fun x =>
      (x.2, SignType.sign (intPairing (wallNormal x.2.normal) (deriv γ x.1)))) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, crossingProduct_cons, ← ih]
    rfl

/-- Crossing the same walls back, in the opposite order, gives the inverse. -/
theorem crossingProduct_reverse (q : kˣ) (l : List (Wall B k × SignType))
    (hl : ∀ x ∈ l, x.2 ≠ 0) :
    crossingComp B (crossingProduct q (l.reverse.map fun x => (x.1, -x.2))) (crossingProduct q l) =
      fun _ => 1 := by
  induction l with
  | nil => exact crossingComp_one_left _
  | cons x l ih =>
    rw [List.reverse_cons, List.map_append, List.map_singleton, crossingProduct_append,
      crossingProduct_singleton, crossingProduct_cons, Cluster.crossingComp_assoc,
      ← Cluster.crossingComp_assoc (wallAutomorphism x.1 q (-x.2)),
      ih fun y hy => hl y (List.mem_cons_of_mem x hy), crossingComp_one_right]
    exact crossingComp_wallAutomorphism_neg x.1 q (hl x List.mem_cons_self)

end Product

section TypeA2

/-- The line `x₁ = 0` of type `A₂` towards its negative side maps `z ^ (2, 0)` to a series whose
coefficient at `z ^ (2, 1)` is the quantum integer `[2] = q + q⁻¹`. -/
theorem coeff_wallAutomorphism_lineWall (q : ℚˣ) :
    MvPowerSeries.coeff lineNormal (wallAutomorphism lineWall q (-1) ![2, 0]) =
      (q : ℚ) + ((q⁻¹ : ℚˣ) : ℚ) := by
  have hs : wallHeight lineWall.normal ![2, 0] = 2 := by
    rw [show lineWall.normal = lineNormal from rfl, wallHeight, wallNormal_lineNormal]
    simp [dotProduct]
  have h := coeff_crossing_normal_of_wallHeight_eq_two lineWall q hs
  rw [show lineWall.normal = lineNormal from rfl,
    show lineWall.series = 1 + PowerSeries.X from rfl] at h
  rw [wallAutomorphism, h]
  simp

/-- The quantum parameter matters: for `q = 2` the line has another automorphism than for
`q = 1`. -/
theorem wallAutomorphism_two_ne_one :
    wallAutomorphism lineWall (Units.mk0 (2 : ℚ) two_ne_zero) (-1) ≠
      wallAutomorphism lineWall 1 (-1) := by
  intro h
  have h1 := coeff_wallAutomorphism_lineWall (Units.mk0 (2 : ℚ) two_ne_zero)
  rw [h, coeff_wallAutomorphism_lineWall] at h1
  norm_num at h1

/-- **The pentagon identity.** From the first quadrant to the third, a path may cross the two lines
of type `A₂` in one order, or in the other order and the ray of `(1, -1)` in between: the products
of the crossings are the same. -/
theorem crossingProduct_pentagon (q : ℚˣ) :
    crossingProduct q [(a2Wall2, -1), (a2Wall3, -1), (a2Wall1, -1)] =
      crossingProduct q [(a2Wall1, -1), (a2Wall2, -1)] := by
  simp only [crossingProduct_cons, crossingProduct_nil, crossingComp_one_left]
  rw [← Cluster.crossingComp_assoc]
  exact a2_pentagon q

/-- The order matters: the crossings of the two lines of type `A₂` do not commute. -/
theorem crossingProduct_ne_swap :
    crossingProduct 1 [(lineWall, -1), (secondLineWall, -1)] ≠
      crossingProduct 1 [(secondLineWall, -1), (lineWall, -1)] := by
  simp only [crossingProduct_cons, crossingProduct_nil, crossingComp_one_left]
  exact crossingComp_lineWall_secondLineWall_ne

end TypeA2

section WallProduct

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

/-- Off the support of the diagram the product is empty. -/
theorem wallProductAt_of_notMem_support (𝔇 : ScatteringDiagram B k) (N : ℕ) {x : ι → ℝ}
    (hx : x ∉ 𝔇.support) : wallProductAt 𝔇 N x = 1 := by
  have h : {W | W ∈ 𝔇.walls ∧ W.NontrivialAt N ∧ x ∈ W.support} = ∅ :=
    Set.eq_empty_of_forall_notMem fun W hW => hx ((mem_support_iff 𝔇 x).2 ⟨W, hW.1, hW.2.2⟩)
  rw [wallProductAt, h, finprod_mem_empty]

/-- The product as one over a list of the walls. -/
theorem wallProductAt_eq_prod (𝔇 : ScatteringDiagram B k) (N : ℕ) (x : ι → ℝ)
    {l : List (Wall B k)} (hl : l.Nodup)
    (h : ∀ W, W ∈ l ↔ W ∈ 𝔇.walls ∧ W.NontrivialAt N ∧ x ∈ W.support) :
    wallProductAt 𝔇 N x = (l.map Wall.series).prod := by
  classical
  have e : {W | W ∈ 𝔇.walls ∧ W.NontrivialAt N ∧ x ∈ W.support} = ↑l.toFinset := by
    ext W
    rw [Finset.mem_coe, List.mem_toFinset, h W]
    rfl
  rw [wallProductAt, e, finprod_mem_coe_finset, List.prod_toFinset _ hl]

/-- The walls through a point as a list. -/
theorem exists_list_walls (𝔇 : ScatteringDiagram B k) (N : ℕ) (x : ι → ℝ) :
    ∃ l : List (Wall B k), l.Nodup ∧
      ∀ W, W ∈ l ↔ W ∈ 𝔇.walls ∧ W.NontrivialAt N ∧ x ∈ W.support := by
  have hfin : {W | W ∈ 𝔇.walls ∧ W.NontrivialAt N ∧ x ∈ W.support}.Finite :=
    (𝔇.finite_nontrivialAt N).subset fun W hW => ⟨hW.1, hW.2.1⟩
  exact ⟨hfin.toFinset.toList, hfin.toFinset.nodup_toList, fun W => by
    rw [Finset.mem_toList, hfin.mem_toFinset]
    rfl⟩

/-- The constant term of the product is `1`. -/
theorem constantCoeff_wallProductAt (𝔇 : ScatteringDiagram B k) (N : ℕ) (x : ι → ℝ) :
    PowerSeries.constantCoeff (wallProductAt 𝔇 N x) = 1 := by
  obtain ⟨l, hl, h⟩ := exists_list_walls 𝔇 N x
  rw [wallProductAt_eq_prod 𝔇 N x hl h, map_list_prod, List.map_map]
  exact List.prod_eq_one fun a ha => by
    obtain ⟨W, -, rfl⟩ := List.mem_map.1 ha
    exact W.series_constantCoeff

/-- **The element of the walls through a point.** Let all walls through the point `x` that are
non-trivial to the order `N` have the normal of a wall `V` whose function is the product at `x`.
Then the product of the crossings of these walls, in any order and all in the same direction, is the
crossing of `V`. -/
theorem crossingProduct_eq_wallAutomorphism [DecidableEq ι] (𝔇 : ScatteringDiagram B k) (N : ℕ)
    (x : ι → ℝ) {l : List (Wall B k)} (hl : l.Nodup)
    (h : ∀ W, W ∈ l ↔ W ∈ 𝔇.walls ∧ W.NontrivialAt N ∧ x ∈ W.support) {V : Wall B k}
    (hn : ∀ W ∈ l, W.normal = V.normal) (hV : V.series = wallProductAt 𝔇 N x) (q : kˣ)
    (σ : SignType) :
    crossingProduct q (l.map fun W => (W, σ)) = wallAutomorphism V q σ := by
  rw [wallProductAt_eq_prod 𝔇 N x hl h] at hV
  clear h hl
  induction l generalizing V with
  | nil =>
    rw [List.map_nil, List.prod_nil] at hV
    funext m
    ext ν
    have h0 : ¬ V.NontrivialAt ν.degree := not_nontrivialAt_of_series_eq_one V hV _
    exact (V.coeff_crossing_of_not_nontrivialAt q σ m h0 le_rfl).symm
  | cons W l ih =>
    have hc : PowerSeries.constantCoeff (l.map Wall.series).prod = 1 := by
      rw [map_list_prod, List.map_map]
      exact List.prod_eq_one fun a ha => by
        obtain ⟨U, -, rfl⟩ := List.mem_map.1 ha
        exact U.series_constantCoeff
    let V' : Wall B k := { V with series := (l.map Wall.series).prod, series_constantCoeff := hc }
    rw [List.map_cons, crossingProduct_cons,
      ih (V := V') (fun U hU => hn U (List.mem_cons_of_mem W hU)) rfl]
    exact Wall.crossingComp_crossing_of_series_eq_mul W V' V (hn W List.mem_cons_self) rfl
      (by rw [hV, List.map_cons, List.prod_cons]) q σ

/-- The terms of degree at most `N` do not change when the order grows: at a point whose walls all
have the normal `n`, the coefficient of `X ^ j` is the same for all orders from `j * d(n)` on. -/
theorem coeff_wallProductAt_of_le (𝔇 : ScatteringDiagram B k) {N N' : ℕ} (hN : N ≤ N')
    {x : ι → ℝ} {n : ex →₀ ℕ} (hn : ∀ W ∈ 𝔇.walls, x ∈ W.support → W.normal = n) {j : ℕ}
    (hj : j * n.degree ≤ N) :
    PowerSeries.coeff j (wallProductAt 𝔇 N' x) = PowerSeries.coeff j (wallProductAt 𝔇 N x) := by
  have hfin : {W | W ∈ 𝔇.walls ∧ W.NontrivialAt N' ∧ x ∈ W.support}.Finite :=
    (𝔇.finite_nontrivialAt N').subset fun W hW => ⟨hW.1, hW.2.1⟩
  have hsub : {W | W ∈ 𝔇.walls ∧ W.NontrivialAt N ∧ x ∈ W.support} ⊆
      {W | W ∈ 𝔇.walls ∧ W.NontrivialAt N' ∧ x ∈ W.support} := fun W hW =>
    ⟨hW.1, nontrivialAt_mono W hN hW.2.1, hW.2.2⟩
  have hdvd : PowerSeries.X ^ (j + 1) ∣
      (∏ᶠ W ∈ {W | W ∈ 𝔇.walls ∧ W.NontrivialAt N' ∧ x ∈ W.support} \
        {W | W ∈ 𝔇.walls ∧ W.NontrivialAt N ∧ x ∈ W.support}, W.series) - 1 := by
    refine finprod_mem_induction (fun f : PowerSeries k => PowerSeries.X ^ (j + 1) ∣ f - 1)
      (by simp) (fun f g hf hg => X_pow_dvd_mul_sub_one hf hg) fun W hW => ?_
    rw [PowerSeries.X_pow_dvd_iff]
    intro i hi
    rw [map_sub, PowerSeries.coeff_one]
    by_cases hi0 : i = 0
    · rw [if_pos hi0, hi0, PowerSeries.coeff_zero_eq_constantCoeff_apply, W.series_constantCoeff,
        sub_self]
    · rw [if_neg hi0, sub_zero]
      by_contra hc
      refine hW.2 ⟨hW.1.1, ⟨i, Nat.pos_of_ne_zero hi0, ?_, hc⟩, hW.1.2.2⟩
      rw [hn W hW.1.1 hW.1.2.2]
      exact (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 hi)).trans hj
  obtain ⟨g, hg⟩ := hdvd
  rw [wallProductAt, ← finprod_mem_mul_sdiff hsub hfin, eq_add_of_sub_eq hg, mul_add, mul_one,
    mul_left_comm, map_add, PowerSeries.coeff_X_pow_mul', if_neg (by omega), zero_add]
  rfl

/-- In type `A₂` the product at the point `(0, 1)` is the function `1 + X` of the first wall, the
only one through this point, from the order `1` on. -/
theorem wallProductAt_a2Diagram_line {N : ℕ} (hN : 1 ≤ N) :
    wallProductAt a2Diagram N ![0, 1] = 1 + PowerSeries.X := by
  rw [wallProductAt_eq_prod a2Diagram N ![0, 1] (l := [a2Wall1]) (List.nodup_singleton _)]
  · rw [List.map_singleton, List.prod_singleton]
    rfl
  · intro W
    rw [List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨Or.inl rfl, (a2Wall1_nontrivialAt_iff N).2 hN, by rw [a2Wall1_support]; simp⟩
    · rintro ⟨rfl | rfl | rfl, -, h⟩
      · rfl
      · rw [a2Wall2_support] at h
        simp at h
      · rw [a2Wall3_mem_support_iff] at h
        simp at h

/-- The ray of `(1, -1)` in type `A₂`, whose normal has the degree `2`, is counted from the order
`2` on. -/
theorem wallProductAt_a2Diagram_ray (N : ℕ) :
    wallProductAt a2Diagram N ![1, -1] = if 2 ≤ N then 1 + PowerSeries.X else 1 := by
  have hno : ∀ W ∈ a2Diagram.walls, ![1, -1] ∈ W.support → W = a2Wall3 := by
    rintro W (rfl | rfl | rfl) h
    · rw [a2Wall1_support] at h
      simp at h
    · rw [a2Wall2_support] at h
      simp at h
    · rfl
  split_ifs with hN
  · rw [wallProductAt_eq_prod a2Diagram N ![1, -1] (l := [a2Wall3]) (List.nodup_singleton _)]
    · rw [List.map_singleton, List.prod_singleton]
      rfl
    · intro W
      rw [List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨Or.inr (Or.inr rfl), (a2Wall3_nontrivialAt_iff N).2 hN,
          (a2Wall3_mem_support_iff _).2 (by simp)⟩
      · rintro ⟨hW, -, h⟩
        exact hno W hW h
  · rw [wallProductAt_eq_prod a2Diagram N ![1, -1] (l := []) List.nodup_nil]
    · rfl
    · intro W
      refine ⟨fun h => absurd h List.not_mem_nil, ?_⟩
      rintro ⟨hW, hW2, h⟩
      rw [hno W hW h, a2Wall3_nontrivialAt_iff] at hW2
      exact absurd hW2 hN

/-- On the other side of the origin, at `(-1, 1)`, there is no wall: the product is `1`, though the
point lies on the hyperplane of the third wall. -/
theorem wallProductAt_a2Diagram_opposite (N : ℕ) : wallProductAt a2Diagram N ![-1, 1] = 1 :=
  wallProductAt_of_notMem_support a2Diagram N a2_notMem_support

/-- Two walls on the same line `x₁ = 0`, with the functions `1 + X` and `1 + 2 X`: at a point of the
line the two functions are multiplied. -/
theorem wallProductAt_two_walls {N : ℕ} (hN : 1 ≤ N) :
    wallProductAt (ofFinite {a2Wall1, scaledWall 1} (Set.toFinite _)) N ![0, 1] =
      (1 + PowerSeries.X) * (1 + PowerSeries.C 2 * PowerSeries.X) := by
  have hs : (scaledWall 1).series = 1 + PowerSeries.C 2 * PowerSeries.X := by
    change 1 + PowerSeries.C (((1 : ℕ) : ℚ) + 1) * PowerSeries.X = _
    norm_num
  have hne : a2Wall1 ≠ scaledWall 1 := by
    intro h
    have h1 := congrArg (fun W => PowerSeries.coeff 1 W.series) h
    simp only [hs] at h1
    change PowerSeries.coeff 1 (1 + PowerSeries.X : PowerSeries ℚ) = _ at h1
    simp [PowerSeries.coeff_one] at h1
  have hsupp : (scaledWall 1).support = a2Wall1.support := rfl
  have hnt : (scaledWall 1).NontrivialAt N := by
    refine ⟨1, one_pos, ?_, ?_⟩
    · change 1 * (a2e 0).degree ≤ N
      simpa [a2e] using hN
    · rw [hs]
      simp [PowerSeries.coeff_one]
  have hmem : ![0, 1] ∈ a2Wall1.support := by
    rw [a2Wall1_support]
    simp
  rw [wallProductAt_eq_prod _ N ![0, 1] (l := [a2Wall1, scaledWall 1]) (by simpa using hne)]
  · rw [List.map_cons, List.map_singleton, List.prod_cons, List.prod_singleton, hs]
    rfl
  · intro W
    rw [List.mem_cons, List.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, (a2Wall1_nontrivialAt_iff N).2 hN, hmem⟩
      · exact ⟨Or.inr rfl, hnt, hsupp ▸ hmem⟩
    · rintro ⟨h, -, -⟩
      exact h

end WallProduct

end Published3.Cluster.WallCrossingSanity
