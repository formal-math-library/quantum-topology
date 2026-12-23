import Canon.Cluster.Scattering.ClassicalConsistent.Sanity
import Canon.Cluster.Scattering.ClusterDiagram
import Canon.Models.Published5.ClusterScattering.ChamberPaths
import Canon.Models.Published5.ClusterScattering.DiagramEquivalence
import Canon.Models.Published5.ClusterScattering.FamilyDiagram
import Canon.Published5.ClusterScattering.ConsistentFamily
import Canon.Published5.ClusterScattering.GenericPath.Sanity

/-!
# Tests for consistent families of wall functions

The main test compares the notion with the library's consistent scattering diagrams: the diagram is
consistent if and only if the family of the products of the functions of its walls is.  So the
family of type `A₂` is consistent for every quantum parameter, and it is not without the ray of
`(1, -1)`.  Along a path that is generic for all rational hyperplanes a family has one list of
crossings to each order, and only its functions at general points matter.
-/

namespace Published5.Scattering.ConsistentFamilySanity

open Cluster ClassicalConsistentSanity ConsistentSanity

section General

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
variable {k : Type*} [CommRing k]

/-- Every family of wall functions is that of a scattering diagram: up to equivalence, scattering
diagrams and families of wall functions are the same. -/
theorem exists_diagramSeries_eq (F : WallFamily B k) : ∃ 𝔇 : ScatteringDiagram B k,
    ∀ (n : ex →₀ ℕ) (x : ι → ℝ), Finset.univ.gcd n = 1 → IsGeneral x → x ∈ wallHyperplane n →
      diagramSeries 𝔇 n x = F.series n x :=
  ⟨F.diagram, fun _ _ hn hg hx => F.diagramSeries_diagram hn hx hg⟩

/-- The wall functions are constant on the rays from the origin. -/
theorem series_smul (F : WallFamily B k) {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {x : ι → ℝ}
    (hx : x ∈ wallHyperplane n) (hg : IsGeneral x) {r : ℝ} (hr : 0 < r) :
    F.series n (r • x) = F.series n x := by
  ext j
  obtain ⟨S, hS⟩ := F.finite_cones n hn j
  refine hS _ ?_ x hx (hg.smul hr.ne') hg (fun a _ => ?_) j le_rfl
  · exact (wallSubspace n).smul_mem r hx
  · rw [intPairing_smul_right]
    exact mul_nonneg_iff_of_pos_left hr

/-- Along a path that is generic for all rational hyperplanes, the crossings of a family of wall
functions to a given order form one finite list. -/
theorem existsUnique_isCrossingList (F : WallFamily B k) {γ : ℝ → ι → ℝ}
    (hγ : IsGenericPath (rationalHyperplanes ι) γ) (N : ℕ) : ∃! l, F.IsCrossingList γ N l :=
  (hγ.exists_isCrossingList F N).elim fun l hl => ⟨l, hl, fun _ h => h.unique hl⟩

/-- To the order `0` a path crosses nothing. -/
theorem isCrossingList_zero (F : WallFamily B k) (γ : ℝ → ι → ℝ) : F.IsCrossingList γ 0 [] := by
  refine ⟨List.Pairwise.nil, fun a => iff_of_false (by simp) ?_⟩
  rintro ⟨-, -, n, hn, hN, -⟩
  rw [(Finsupp.degree_eq_zero_iff _).1 (Nat.le_zero.1 hN)] at hn
  exact one_ne_zero (hn.symm.trans (Finset.gcd_eq_zero_iff.2 fun _ _ => rfl))

/-- Two families with the same functions at the general points have the same crossings. -/
theorem isCrossingList_congr {F F' : WallFamily B k}
    (h : ∀ (n : ex →₀ ℕ) (x : ι → ℝ), Finset.univ.gcd n = 1 → IsGeneral x → x ∈ wallHyperplane n →
      F.series n x = F'.series n x) {γ : ℝ → ι → ℝ}
    (hγ : IsGenericPath (rationalHyperplanes ι) γ) (N : ℕ) (l : List (ℝ × Wall B k)) :
    F.IsCrossingList γ N l ↔ F'.IsCrossingList γ N l :=
  ⟨fun hl => hl.congr h hγ, fun hl => hl.congr (fun n x hn hx hnx => (h n x hn hx hnx).symm) hγ⟩

variable [DecidableEq ι]

/-- Only the functions at the general points matter for the consistency of a family. -/
theorem isQuantumConsistent_congr {F F' : WallFamily B k}
    (h : ∀ (n : ex →₀ ℕ) (x : ι → ℝ), Finset.univ.gcd n = 1 → IsGeneral x → x ∈ wallHyperplane n →
      F.series n x = F'.series n x) (q : kˣ) :
    F.IsQuantumConsistent q ↔ F'.IsQuantumConsistent q := by
  refine forall_congr' fun γ => forall_congr' fun γ' => forall_congr' fun hγ =>
    forall_congr' fun hγ' => ?_
  simp only [isCrossingList_congr h hγ, isCrossingList_congr h hγ']

/-- Two scattering diagrams are equivalent if and only if their families of wall functions agree at
the general points. -/
theorem isEquivalent_iff (hB : ∀ i j : ex, B i j = -B j i) (hI : Function.Injective B.mulVec)
    (𝔇 𝔇' : ScatteringDiagram B k) : 𝔇.IsEquivalent 1 𝔇' ↔
      ∀ (n : ex →₀ ℕ) (x : ι → ℝ), Finset.univ.gcd n = 1 → IsGeneral x → x ∈ wallHyperplane n →
        (diagramFamily hB hI 𝔇).series n x = (diagramFamily hB hI 𝔇').series n x := by
  refine Iff.trans ?_ (forall_coeff_eq_iff_diagramSeries_eq hB hI 𝔇 𝔇' 1)
  simp only [ScatteringDiagram.IsEquivalent, classicalPathOrderedProduct_one,
    (multipliers_one (B := B)).2.1, forall_const]

/-- A scattering diagram is consistent if and only if its family of wall functions is. -/
theorem isQuantumConsistent_diagramFamily (hB : ∀ i j : ex, B i j = -B j i)
    (hI : Function.Injective B.mulVec) (𝔇 : ScatteringDiagram B k) (q : kˣ) :
    (diagramFamily hB hI 𝔇).IsQuantumConsistent q ↔ 𝔇.IsQuantumConsistent q :=
  isQuantumConsistent_diagramFamily_iff hB hI

/-- A family of wall functions is consistent if and only if it is the family of a consistent
scattering diagram. -/
theorem isQuantumConsistent_iff_exists_diagram (F : WallFamily B k) (q : kˣ) :
    F.IsQuantumConsistent q ↔ ∃ 𝔇 : ScatteringDiagram B k, 𝔇.IsQuantumConsistent q ∧
      ∀ (n : ex →₀ ℕ) (x : ι → ℝ), Finset.univ.gcd n = 1 → IsGeneral x → x ∈ wallHyperplane n →
        diagramSeries 𝔇 n x = F.series n x := by
  have key : ∀ 𝔇 : ScatteringDiagram B k, (∀ (n : ex →₀ ℕ) (x : ι → ℝ), Finset.univ.gcd n = 1 →
      IsGeneral x → x ∈ wallHyperplane n → diagramSeries 𝔇 n x = F.series n x) →
      (F.IsQuantumConsistent q ↔ 𝔇.IsQuantumConsistent q) := fun 𝔇 h =>
    (isQuantumConsistent_congr (F' := diagramFamily F.skew F.injective 𝔇)
      (fun n x hn hg hx => (h n x hn hg hx).symm) q).trans
        (isQuantumConsistent_diagramFamily _ _ 𝔇 q)
  obtain ⟨𝔇, h𝔇⟩ := exists_diagramSeries_eq F
  exact ⟨fun h => ⟨𝔇, (key 𝔇 h𝔇).1 h, h𝔇⟩, fun ⟨𝔇', h, h'⟩ => (key 𝔇' h').2 h⟩

/-- For the quantum parameter `1` a family is consistent if and only if the composite of the
automorphisms `z ^ m ↦ z ^ m * f ^ (ε * ⟨n₀, m⟩)` along a generic path depends only on the end
points of the path.  Here `f` is the function of the wall that is crossed, at the monomial of the
wall, and `ε` is `1` when the velocity of the path is negative on the normal `n₀`, and `-1` when it
is positive. -/
theorem isQuantumConsistent_one_iff (F : WallFamily B k) (U : Wall B k → (MvPowerSeries ex k)ˣ)
    (hU : ∀ W : Wall B k, (U W : MvPowerSeries ex k) =
      PowerSeries.subst (MvPowerSeries.monomial W.normal (1 : k)) W.series) :
    F.IsQuantumConsistent 1 ↔ ∀ γ γ' : ℝ → ι → ℝ, IsGenericPath (rationalHyperplanes ι) γ →
      IsGenericPath (rationalHyperplanes ι) γ' → γ 0 = γ' 0 → γ 1 = γ' 1 →
      ∀ (ν : ex →₀ ℕ) (l l' : List (ℝ × Wall B k)),
        F.IsCrossingList γ ν.degree l → F.IsCrossingList γ' ν.degree l' → ∀ m : ι → ℤ,
          MvPowerSeries.coeff ν (classicalProduct U γ l m) =
            MvPowerSeries.coeff ν (classicalProduct U γ' l' m) := by
  have key : ∀ {γ : ℝ → ι → ℝ}, IsGenericPath (rationalHyperplanes ι) γ → ∀ {N : ℕ}
      {l : List (ℝ × Wall B k)}, F.IsCrossingList γ N l →
        pathOrderedProduct 1 γ l = classicalProduct U γ l := by
    intro γ hγ N l hl
    have h : ∀ a ∈ l, SignType.sign (intPairing (wallNormal a.2.normal) (deriv γ a.1)) ≠ 0 := by
      intro a ha
      obtain ⟨h0, h1, n, hn, -, hx, ha'⟩ := (hl.2 a).1 ha
      refine sign_ne_zero.2 (hγ.intPairing_deriv_ne_zero a.1 ⟨h0.le, h1.le⟩ _
        (wallNormal_ne_zero (wall_normal_ne_zero a.2)) ?_)
      rw [ha']
      exact hx
    clear hl
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [Cluster.pathOrderedProduct_cons, classicalProduct,
        ih fun b hb => h b (List.mem_cons_of_mem a hb)]
      congr 1
      funext m
      exact a.2.crossing_one_eq_zpow (hU a.2) (h a List.mem_cons_self) m
  refine forall_congr' fun γ => forall_congr' fun γ' => forall_congr' fun hγ =>
    forall_congr' fun hγ' => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun ν =>
      forall_congr' fun l => forall_congr' fun l' => forall_congr' fun hl =>
        forall_congr' fun hl' => ?_
  rw [key hγ hl, key hγ' hl']

/-- The path-ordered product of a consistent family along a generic path from `C⁺` to `C⁻` depends
neither on the path nor on its end points. -/
theorem exists_forall_coeff_eq {F : WallFamily B k} {q : kˣ} (hF : F.IsQuantumConsistent q) :
    ∃ p : (ι → ℤ) → MvPowerSeries ex k, ∀ γ : ℝ → ι → ℝ,
      IsGenericPath (rationalHyperplanes ι) γ → γ 0 ∈ positiveChamber ex →
      -γ 1 ∈ positiveChamber ex → ∀ (ν : ex →₀ ℕ) (l : List (ℝ × Wall B k)),
        F.IsCrossingList γ ν.degree l → ∀ m : ι → ℤ,
          MvPowerSeries.coeff ν (pathOrderedProduct q γ l m) = MvPowerSeries.coeff ν (p m) := by
  by_cases h : ∃ γ : ℝ → ι → ℝ, IsGenericPath (rationalHyperplanes ι) γ ∧
      γ 0 ∈ positiveChamber ex ∧ -γ 1 ∈ positiveChamber ex
  · obtain ⟨γ₀, hγ₀, h0, h1⟩ := h
    choose L hL using fun N => hγ₀.exists_isCrossingList F N
    exact ⟨fun m ν => MvPowerSeries.coeff ν (pathOrderedProduct q γ₀ (L ν.degree) m),
      fun γ hγ h0' h1' ν l hl m => hF.coeff_eq_of_chambers hγ hγ₀ h0' h0 h1' h1 hl (hL _) m⟩
  · exact ⟨fun _ => 1, fun γ hγ h0 h1 => absurd ⟨γ, hγ, h0, h1⟩ h⟩

end General

section TypeA2

open WallSanity DiagramSanity GenericPathSanity

/-- The family of wall functions of type `A₂`: the function `1 + X` on the two coordinate lines and
on the ray of `(1, -1)`, and `1` elsewhere. -/
noncomputable def a2Family : WallFamily a2B ℚ where
  series n x := open Classical in
    if n = a2e 0 ∨ n = a2e 1 ∨ n = a2e 0 + a2e 1 ∧ 0 ≤ x 0 then 1 + PowerSeries.X else 1
  skew := a2B_skew
  injective := a2B_injective
  series_constantCoeff n x := by split_ifs <;> simp
  finite_cones n _ _ := ⟨{![1, 0]}, fun x _ y _ _ _ h j _ => by
    have h0 : 0 ≤ x 0 ↔ 0 ≤ y 0 := by simpa [intPairing_fin_two] using h
    simp only [h0]⟩

/-- The family of the two initial walls of type `A₂`: the function `1 + X` on the two coordinate
lines and `1` elsewhere. -/
noncomputable def a2InitialFamily : WallFamily a2B ℚ where
  series n _ := open Classical in if n = a2e 0 ∨ n = a2e 1 then 1 + PowerSeries.X else 1
  skew := a2B_skew
  injective := a2B_injective
  series_constantCoeff n x := by split_ifs <;> simp
  finite_cones _ _ _ := ⟨∅, fun _ _ _ _ _ _ _ _ _ => rfl⟩

/-- The normals of the three walls of type `A₂` are different. -/
theorem a2e_ne : a2e 0 ≠ a2e 1 ∧ a2e 0 ≠ a2e 0 + a2e 1 ∧ a2e 1 ≠ a2e 0 + a2e 1 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := DFunLike.congr_fun h ⟨0, Finset.mem_univ 0⟩
    simp [a2e] at this
  · have := DFunLike.congr_fun h ⟨1, Finset.mem_univ 1⟩
    simp [a2e] at this
  · have := DFunLike.congr_fun h ⟨0, Finset.mem_univ 0⟩
    simp [a2e] at this

/-- The wall functions may differ on the two rays of a line. -/
theorem exists_series_eq_ite : ∃ F : WallFamily a2B ℚ, ∀ x : Fin 2 → ℝ,
    F.series (a2e 0 + a2e 1) x = if 0 ≤ x 0 then 1 + PowerSeries.X else 1 := by
  refine ⟨a2Family, fun x => ?_⟩
  obtain ⟨-, h0, h1⟩ := a2e_ne
  simp [a2Family, h0.symm, h1.symm]

/-- No family of type `A₂` has on the line `x₁ = 0` the function `1 + X` at the points with `x₂ < 1`
only. -/
theorem not_exists_series_eq_ite : ¬ ∃ F : WallFamily a2B ℚ, ∀ x : Fin 2 → ℝ,
    F.series (a2e 0) x = if x 1 < 1 then 1 + PowerSeries.X else 1 := by
  rintro ⟨F, hF⟩
  have h := series_smul F (n := a2e 0) (a2_gcd_eq_one 0 (by simp [a2e])) (x := ![0, 1 / 2])
    (by rw [a2_wallHyperplane]; simp [a2e])
    ((isGeneral_plane_iff _).2 fun h => by simpa using congrFun h 1) (zero_lt_four (α := ℝ))
  rw [hF, hF, if_neg (by norm_num), if_pos (by norm_num)] at h
  simpa [PowerSeries.coeff_one] using congrArg (PowerSeries.coeff 1) h

/-- The family of the scattering diagram of type `A₂`. -/
theorem diagramSeries_a2Diagram {n : (Finset.univ : Finset (Fin 2)) →₀ ℕ} {x : Fin 2 → ℝ}
    (hnx : x ∈ wallHyperplane n) : diagramSeries a2Diagram n x = a2Family.series n x := by
  classical
  obtain ⟨h01, h03, h13⟩ := a2e_ne
  have h12 : a2Wall1 ≠ a2Wall2 := fun h => h01 (congrArg Wall.normal h)
  have h13' : a2Wall1 ≠ a2Wall3 := fun h => h03 (congrArg Wall.normal h)
  have h23 : a2Wall2 ≠ a2Wall3 := fun h => h13 (congrArg Wall.normal h)
  rw [diagramSeries_eq_prod a2Diagram n x
    (({a2Wall1, a2Wall2, a2Wall3} : Finset (Wall a2B ℚ)).filter
      fun W => W.normal = n ∧ x ∈ W.support) fun W => by
      rw [Finset.mem_filter]
      exact and_congr_left fun _ => by simp [a2Diagram, ofFinite],
    Finset.prod_filter, Finset.prod_insert (by simp [h12, h13']),
    Finset.prod_insert (by simp [h23]), Finset.prod_singleton]
  rw [a2_wallHyperplane] at hnx
  change (if a2e 0 = n ∧ _ then 1 + PowerSeries.X else 1) * ((if a2e 1 = n ∧ _ then
    1 + PowerSeries.X else 1) * (if a2e 0 + a2e 1 = n ∧ _ then 1 + PowerSeries.X else 1)) =
    if n = a2e 0 ∨ n = a2e 1 ∨ n = a2e 0 + a2e 1 ∧ 0 ≤ x 0 then 1 + PowerSeries.X else 1
  rw [a2Wall1_support, a2Wall2_support, a2Wall3_mem_support_iff]
  by_cases h0 : n = a2e 0
  · subst h0
    simp [a2e] at hnx
    simp [h01.symm, h03.symm, hnx]
  by_cases h1 : n = a2e 1
  · subst h1
    simp [a2e] at hnx
    simp [h01, h13.symm, hnx]
  by_cases h3 : n = a2e 0 + a2e 1
  · subst h3
    simp [a2e] at hnx
    simp [h03, h13, h03.symm, h13.symm, hnx]
  · simp [h0, h1, h3, Ne.symm h0, Ne.symm h1, Ne.symm h3]

/-- The family of the diagram of the two initial walls of type `A₂`. -/
theorem diagramSeries_a2Initial {n : (Finset.univ : Finset (Fin 2)) →₀ ℕ} {x : Fin 2 → ℝ}
    (hnx : x ∈ wallHyperplane n) : diagramSeries a2Initial n x = a2InitialFamily.series n x := by
  classical
  obtain ⟨h01, -, -⟩ := a2e_ne
  have h12 : a2Wall1 ≠ a2Wall2 := fun h => h01 (congrArg Wall.normal h)
  rw [diagramSeries_eq_prod a2Initial n x (({a2Wall1, a2Wall2} : Finset (Wall a2B ℚ)).filter
    fun W => W.normal = n ∧ x ∈ W.support) fun W => by
      rw [Finset.mem_filter]
      exact and_congr_left fun _ => by simp [a2Initial, ofFinite],
    Finset.prod_filter, Finset.prod_insert (by simp [h12]), Finset.prod_singleton]
  rw [a2_wallHyperplane] at hnx
  change (if a2e 0 = n ∧ _ then 1 + PowerSeries.X else 1) * (if a2e 1 = n ∧ _ then
    1 + PowerSeries.X else 1) = if n = a2e 0 ∨ n = a2e 1 then 1 + PowerSeries.X else 1
  rw [a2Wall1_support, a2Wall2_support]
  by_cases h0 : n = a2e 0
  · subst h0
    simp [a2e] at hnx
    simp [h01.symm, hnx]
  by_cases h1 : n = a2e 1
  · subst h1
    simp [a2e] at hnx
    simp [h01, hnx]
  · simp [h0, h1, Ne.symm h0, Ne.symm h1]

/-- The family of wall functions of type `A₂` is consistent for every quantum parameter: the
pentagon identity. -/
theorem a2Family_isQuantumConsistent (q : ℚˣ) : a2Family.IsQuantumConsistent q := by
  exact (isQuantumConsistent_congr (F := diagramFamily a2B_skew a2B_injective a2Diagram)
    (fun n x _ _ hnx => diagramSeries_a2Diagram hnx) q).1
      ((isQuantumConsistent_diagramFamily _ _ _ q).2 (a2Diagram_isQuantumConsistent q))

/-- Without the ray of `(1, -1)` the family of type `A₂` is not consistent, for any quantum
parameter: the crossings of the two coordinate lines do not commute. -/
theorem not_isQuantumConsistent_a2InitialFamily (q : ℚˣ) :
    ¬ a2InitialFamily.IsQuantumConsistent q := by
  rw [← isQuantumConsistent_congr (F := diagramFamily a2B_skew a2B_injective a2Initial)
    (fun n x _ _ hnx => diagramSeries_a2Initial hnx) q, isQuantumConsistent_diagramFamily]
  exact not_isQuantumConsistent_a2Initial q

/-- The function of the family of type `A₂` on a coordinate line is that of the initial wall. -/
theorem a2Family_wall (j : Fin 2) (hn : Finset.univ.gcd (a2e j) = 1) (x : Fin 2 → ℝ) :
    a2Family.wall (a2e j) hn x = initialWall a2B_skew a2B_injective ℚ ⟨j, Finset.mem_univ j⟩ := by
  unfold WallFamily.wall initialWall
  congr 1
  refine if_pos ?_
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

/-- The straight path from `(1, √2)` to `(-√2, -1)` is generic for all rational lines. -/
theorem isGenericPath_diagonal : IsGenericPath (rationalHyperplanes (Fin 2))
    (AffineMap.lineMap ![1, √2] ![-√2, -1]) := by
  refine isGenericPath_lineMap_iff.2 ⟨fun h => ?_, ?_, fun n hn h => ?_, ?_⟩
  · have h1 : (1 : ℝ) = -√2 := congrFun h 0
    linarith [Real.sqrt_nonneg 2]
  · simpa using intPairing_mul_sqrt_two_ne_zero one_ne_zero one_ne_zero
  · rw [intPairing_fin_two] at h
    obtain ⟨h1, h0⟩ := eq_zero_of_add_mul_sqrt_two (a := n 1) (b := n 0) (by
      simp at h
      linarith)
    exact hn (funext fun i => by fin_cases i <;> assumption)
  · rintro x ⟨s, t, hs, ht, hst, rfl⟩
    refine (isGeneral_plane_iff _).2 fun h => ?_
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    have h2 : s * √2 * √2 = s * 2 := by rw [mul_assoc, Real.mul_self_sqrt zero_le_two]
    rw [show s * √2 = t by linarith] at h2
    have hs0 : s = 0 := by linarith
    rw [hs0, zero_mul] at h1
    linarith

/-- This path crosses first the line `x₁ = 0`, at the time `√2 - 1`, and then the line `x₂ = 0`, at
the time `2 - √2`: to the order `1` these are the crossings of the family of type `A₂`. -/
theorem a2Family_isCrossingList :
    a2Family.IsCrossingList (AffineMap.lineMap ![1, √2] ![-√2, -1] : ℝ → Fin 2 → ℝ) 1
      [(√2 - 1, initialWall a2B_skew a2B_injective ℚ ⟨0, Finset.mem_univ 0⟩),
        (2 - √2, initialWall a2B_skew a2B_injective ℚ ⟨1, Finset.mem_univ 1⟩)] := by
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have h1 : 1 < √2 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  have h2 : √2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hγ : ∀ t : ℝ, (AffineMap.lineMap ![1, √2] ![-√2, -1] t : Fin 2 → ℝ) =
      ![1 - t * (1 + √2), √2 - t * (1 + √2)] := by
    intro t
    rw [AffineMap.lineMap_apply_module']
    funext i
    fin_cases i <;> simp <;> ring
  have hmem : ∀ (j : Fin 2) (x : Fin 2 → ℝ), x ∈ wallHyperplane (a2e j) ↔ x j = 0 := by
    intro j x
    rw [a2_wallHyperplane]
    fin_cases j <;> simp [a2e]
  have h0t : ∀ t : ℝ, 1 - t * (1 + √2) = 0 ↔ t = √2 - 1 := fun t => by
    constructor
    · intro h
      linear_combination (1 - √2) * h - t * hsq
    · rintro rfl
      linear_combination -hsq
  have h1t : ∀ t : ℝ, √2 - t * (1 + √2) = 0 ↔ t = 2 - √2 := fun t => by
    constructor
    · intro h
      linear_combination (1 - √2) * h - t * hsq + hsq
    · rintro rfl
      linear_combination hsq
  refine ⟨by simp; linarith, fun a => ?_⟩
  rw [List.mem_cons, List.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · refine ⟨by linarith, by linarith, a2e 0, a2_gcd_eq_one 0 (by simp [a2e]), by simp [a2e], ?_,
        (a2Family_wall 0 _ _).symm⟩
      rw [hmem, hγ]
      exact (h0t _).2 rfl
    · refine ⟨by linarith, by linarith, a2e 1, a2_gcd_eq_one 1 (by simp [a2e]), by simp [a2e], ?_,
        (a2Family_wall 1 _ _).symm⟩
      rw [hmem, hγ]
      exact (h1t _).2 rfl
  · rintro ⟨-, -, n, hn, hN, hx, ha⟩
    have hn' : n = a2e 0 ∨ n = a2e 1 := by
      obtain ⟨⟨j, hj⟩, rfl⟩ := exists_eq_single hn hN
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hn' with rfl | rfl
    · rw [hmem, hγ] at hx
      exact Or.inl (Prod.ext ((h0t _).1 hx) (ha.trans (a2Family_wall 0 _ _)))
    · rw [hmem, hγ] at hx
      exact Or.inr (Prod.ext ((h1t _).1 hx) (ha.trans (a2Family_wall 1 _ _)))

/-- To the first order the path-ordered product of the family of type `A₂` along this path maps the
variable `A i` to `A i * (1 + X i)`, for every quantum parameter. -/
theorem a2Family_pathOrderedProduct (q : ℚˣ) {l : List (ℝ × Wall a2B ℚ)}
    (hl : a2Family.IsCrossingList (AffineMap.lineMap ![1, √2] ![-√2, -1] : ℝ → Fin 2 → ℝ) 1 l)
    (i j : Fin 2) : MvPowerSeries.coeff (a2e j) (pathOrderedProduct q
      (AffineMap.lineMap ![1, √2] ![-√2, -1] : ℝ → Fin 2 → ℝ) l (Pi.single i 1)) =
        if i = j then 1 else 0 := by
  rw [hl.unique a2Family_isCrossingList]
  let W (c : Fin 2) := initialWall a2B_skew a2B_injective ℚ ⟨c, Finset.mem_univ c⟩
  have hσ (c : Fin 2) (t : ℝ) : SignType.sign (intPairing (wallNormal (W c).normal)
      (deriv (AffineMap.lineMap ![1, √2] ![-√2, -1] : ℝ → Fin 2 → ℝ) t)) = -1 := by
    rw [AffineMap.hasDerivAt_lineMap.deriv, sign_eq_neg_one_iff]
    have := Real.sqrt_nonneg 2
    fin_cases c
    · exact (a2Wall1_intPairing _).trans_lt (by simp; linarith)
    · exact (a2Wall2_intPairing _).trans_lt (by simp; linarith)
  have h1 (c : Fin 2) : MvPowerSeries.coeff (a2e c) ((W c).crossing q (-1) (Pi.single i 1)) =
      if i = c then 1 else 0 := by
    have h : wallHeight (a2e c) (Pi.single i 1) = if i = c then 1 else 0 := by
      fin_cases i <;> fin_cases c <;> simp [wallHeight, a2_wallNormal, a2e]
    split_ifs at h ⊢
    · refine (coeff_crossing_normal_of_wallHeight_eq_one (W c) q h).trans ?_
      simp [W, initialWall, hyperplaneWall, PowerSeries.coeff_one]
    · rw [crossing_of_wallHeight_eq_zero (W c) _ _ h, MvPowerSeries.coeff_one,
        if_neg (by simp [a2e])]
  have h2 (a b c d : ℕ) (h : a • a2e 0 + b • a2e 1 = c • a2e 0 + d • a2e 1) : a = c ∧ b = d := by
    have h0 := DFunLike.congr_fun h ⟨0, Finset.mem_univ 0⟩
    have h1 := DFunLike.congr_fun h ⟨1, Finset.mem_univ 1⟩
    simp [a2e] at h0 h1
    exact ⟨h0, h1⟩
  rw [pathOrderedProduct_pair, hσ 0, hσ 1]
  fin_cases j
  · have h : 1 • a2e 0 + 0 • a2e 1 = a2e 0 := by simp
    refine (coeff_crossingComp_crossing (W 0) (W 1) q _ _ _ h
      fun a b hab => h2 _ _ _ _ (hab.trans h.symm)).trans ?_
    rw [one_smul, zero_smul, coeff_crossing_zero, mul_one]
    exact h1 0
  · have h : 0 • a2e 0 + 1 • a2e 1 = a2e 1 := by simp
    refine (coeff_crossingComp_crossing (W 0) (W 1) q _ _ _ h
      fun a b hab => h2 _ _ _ _ (hab.trans h.symm)).trans ?_
    rw [one_smul, zero_smul, coeff_crossing_zero, one_mul, wallExponent_zero, add_zero]
    exact h1 1

end TypeA2

end Published5.Scattering.ConsistentFamilySanity
