/-
The signed count of the strips of a regular family as a finite sum.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.LevelMapLaws
import Canon.Models.StatementNotions.SignedPerturbation.ReducedCount

/-!
# Signed counts as finite sums

Every strip of index zero of a regular family has one sign for a coherent system of orientations.
Where finitely many of them have a given multiplicity at the basepoint, the signed count is the sum
of their signs.  On an admissible diagram finitely many miss the basepoint.

## Main results

* `StatementNotions.ConstantStrips.finite_strips`: finitely many strips.
* `StatementNotions.ConstantStrips.signedStripCount_eq_sum`: the count as a sum.
* `StatementNotions.ConstantStrips.levelMap_eq_sum`: the map on the levels of a flavour as a sum.
-/

open scoped Manifold ContDiff ENNReal
open FarFloer.ContactIndependence FloerAnalysis FloerAnalysis.Continuation HeegaardFloer Metric Set
open FloerAnalysis.AnalyticBridge (pointed data)
open FloerAnalysis.FlavourLevels (isSummable_of_finite levelMap_single_apply)

noncomputable section

namespace StatementNotions.ConstantStrips

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation}
  {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
  {J J' : D.StructurePath} {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct} {T : ℝ}

/-- The strips of index zero of the family `K` from `x` to `y` that have multiplicity `n` at the
basepoint, with their classes. -/
def strips (D : AnalyticDiagram X.orientation)
    (K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct) (x y : D.Generator) (n : ℤ) :
    Set (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 ×
      C(closedBall (0 : ℂ) 1, D.SymProduct)) :=
  {p | IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) p.1 0 ∧
    IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint p.1 n ∧
    p.2 ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 p.1}

/-- Zero is the one index of a class as soon as it is an index. -/
theorem maslovIndex_iff {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1} :
    (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ μ ↔
      μ = 0) ↔ IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0 := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  refine ⟨fun h => (h 0).2 rfl, fun h μ => ⟨fun hμ => ?_, fun hμ => hμ ▸ h⟩⟩
  exact (DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ).unique hμ h

/-- A class has one multiplicity at the basepoint at most. -/
theorem multiplicity_iff {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1} {n : ℤ} :
    (∀ m, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      D.basepoint φ m ↔ m = n) ↔
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ n := by
  have hz := DiagramClasses.basepoint_notMem D.isDiagram (a := D.lower) (b := D.upper)
    (fun _ _ => ⟨rfl, rfl⟩) (w' := fun _ => D.basepoint) (fun _ => rfl) 0
  refine ⟨fun h => (h n).2 rfl, fun h m => ⟨fun hm => ?_, fun hm => hm ▸ h⟩⟩
  exact DiagramClasses.hasClassMultiplicity_unique (fun k => (hz k).1) (fun k => (hz k).2) hm h

/-- On the symmetric product of no points there is at most one strip. -/
theorem subsingleton_strips {S : Type*} [TopologicalSpace S] {d : ℕ} (hd : d = 0)
    (Tα Tβ : Set (SymmetricProductSpace S d)) (x y : SymmetricProductSpace S d) :
    Subsingleton (WhitneyClass Tα Tβ x y × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) := by
  subst hd
  have h : Subsingleton C(closedBall (0 : ℂ) 1, SymmetricProductSpace S 0) :=
    ⟨fun _ _ => ContinuousMap.ext fun _ => Subsingleton.elim _ _⟩
  have : Subsingleton (WhitneyClass Tα Tβ x y) := inferInstanceAs (Subsingleton (Quot _))
  infer_instance

/-- On the symmetric product of no points every strip has the sign one. -/
theorem setOf_hasStripSign_of_eq_zero {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} (hd : d = 0) {Tα Tβ : Set (SymmetricProductSpace S d)}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (o : CoherentOrientation 𝒥 Tα Tβ)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} (hJ : J ∈ 𝒥)
    {K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {T : ℝ} {x y : ↥(Tα ∩ Tβ)}
    {φ : WhitneyClass Tα Tβ x.1 y.1} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : u ∈ continuationModuli 𝓘(ℝ, Fin d → ℂ) K Tα Tβ x.1 y.1 φ) :
    {ε : ℤ | HasStripSign o J K T φ u ε} = {((1 : ℤˣ) : ℤ)} := by
  subst hd
  exact ext (PointStrips.hasStripSign_point_iff o hJ K T u hu)

/-- **On an admissible diagram** finitely many strips of a regular family have index zero and miss
the basepoint. -/
theorem finite_strips (hadm : D.IsAdmissible)
    (hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U
      J J' T K) (hR : IsRegularStripFamily (range ∘ D.lower) (range ∘ D.upper) K)
    (x y : D.Generator) : (strips D K x y 0).Finite := by
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with hd | hd
  · have := subsingleton_strips hd (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1
    exact toFinite _
  have hadm' : (pointed D hd).IsAdmissible := by
    refine Diag.isAdmissibleDiagram_of_image D.isDiagram.complexStructure.isEmbedding ?_
    rw [image_univ, D.isDiagram.complexStructure.range_eq, ← range_comp]
    rwa [show range (D.inclusion ∘ fun _ : Fin 1 => D.basepoint) = {D.inclusion D.basepoint} from
      range_const]
  refine ((finite_classes_of_isAdmissible (A := data D hd) (isPathJoining_familyPaths hK)
    (isPath_familyPaths hK) hadm' x y).biUnion (t := fun φ => {φ} ×ˢ {u |
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0 ∧
        u ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ}) fun φ _ => (finite_singleton φ).prod ?_).subset ?_
  · by_cases h0 : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0
    · exact (hR.2 x.1 x.2 y.1 y.2 φ h0).subset fun u hu => hu.2
    · exact finite_empty.subset fun u hu => h0 hu.1
  · rintro ⟨φ, u⟩ ⟨hφ, hz, hu⟩
    exact mem_biUnion ⟨fun _ => multiplicity_iff.2 hz, u, mem_discs_familyPaths hK hu⟩
      ⟨rfl, hφ, hu⟩

/-- Every strip of index zero of a regular family has exactly one sign. -/
theorem exists_setOf_hasStripSign_of_mem (o : D.Orientations)
    (hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U
      J J' T K) (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    (hR : IsRegularStripFamily (range ∘ D.lower) (range ∘ D.upper) K) {x y : D.Generator} {n : ℤ}
    {p : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 ×
      C(closedBall (0 : ℂ) 1, D.SymProduct)} (hp : p ∈ strips D K x y n) :
    ∃ σ : ℤˣ, {ε : ℤ | HasStripSign o J K T p.1 p.2 ε} = {(σ : ℤ)} := by
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with hd | hd
  · exact ⟨1, setOf_hasStripSign_of_eq_zero hd o hJ hp.2.2⟩
  · exact exists_setOf_hasStripSign hd o hK hJ hR.1 hp.1 hp.2.2

open Classical in
/-- **The signed count** of finitely many strips of one multiplicity is the sum of their signs. -/
theorem signedStripCount_eq_sum (o : D.Orientations)
    (hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U
      J J' T K) (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    (hR : IsRegularStripFamily (range ∘ D.lower) (range ∘ D.upper) K) {x y : D.Generator} {n : ℤ}
    {N : Finset (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 ×
      C(closedBall (0 : ℂ) 1, D.SymProduct))} (hN : ∀ p, p ∈ N ↔ p ∈ strips D K x y n)
    {σ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 ×
      C(closedBall (0 : ℂ) 1, D.SymProduct) → ℤˣ}
    (hσ : ∀ p ∈ N, HasStripSign o J K T p.1 p.2 (σ p)) :
    signedStripCount D.basepoint o J K T x y n = ∑ p ∈ N, (σ p : ℤ) := by
  set f : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 ×
      C(closedBall (0 : ℂ) 1, D.SymProduct) → ℤ := fun p =>
    if p ∈ N then stripSign o J K T p.1 p.2 else 0 with hf
  have hsupp : f.support ⊆ N := fun p hp => by
    by_contra h
    exact hp (if_neg h)
  calc signedStripCount D.basepoint o J K T x y n
      = ∑ᶠ φ, ∑ᶠ u, f (φ, u) := finsum_congr fun φ => ?_
    _ = ∑ᶠ p, f p := (finsum_curry f (N.finite_toSet.subset hsupp)).symm
    _ = ∑ p ∈ N, f p := finsum_eq_sum_of_support_subset f hsupp
    _ = ∑ p ∈ N, (σ p : ℤ) := Finset.sum_congr rfl fun p hp => ?_
  · rw [maslovIndex_iff, multiplicity_iff]
    split_ifs with h
    · refine finsum_congr fun u => ?_
      by_cases hu : u ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ
      · rw [finsum_eq_if, if_pos hu, hf]
        exact (if_pos ((hN _).2 ⟨h.1, h.2, hu⟩)).symm
      · rw [finsum_eq_if, if_neg hu, hf]
        exact (if_neg fun h' => hu ((hN _).1 h').2.2).symm
    · exact (finsum_eq_zero_of_forall_eq_zero fun u =>
        if_neg fun h' => h ⟨((hN _).1 h').1, ((hN _).1 h').2.1⟩).symm
  · obtain ⟨τ, hτ⟩ := exists_setOf_hasStripSign_of_mem o hK hJ hR ((hN p).1 hp)
    have h : (σ p : ℤ) ∈ {ε : ℤ | HasStripSign o J K T p.1 p.2 ε} := hσ p hp
    rw [hf]
    simp only [if_pos hp, stripSign, hτ, finsum_mem_singleton]
    exact (mem_singleton_iff.1 (hτ ▸ h)).symm

/-! ### Levels -/

open Classical in
/-- The generator `[y, i]` on the levels `L`: zero unless `i` is one of them. -/
def atLevel (L : Set ℤ) {G : Type*} (y : G) (i : ℤ) : G × L →₀ ℤ :=
  if h : i ∈ L then Finsupp.single (y, ⟨i, h⟩) 1 else 0

/-- A map whose coefficients are sums of numbers `w u` over finite sets of elements `u` of degree
`n u` sends `[x, i]` to the sum of the `w u • [y, i - n u]`. -/
theorem levelMap_eq_sum {G G' : Type*} [Fintype G'] {U : G → G' → Type*} {c : G → G' → ℤ → ℤ}
    {N : ∀ x y, Finset (U x y)} {n w : ∀ x y, U x y → ℤ}
    (hc : ∀ x y k, c x y k = ∑ u ∈ N x y with n x y u = k, w x y u) (L : Set ℤ) :
    levelMap c L = Finsupp.linearCombination ℤ fun p : G × L =>
      ∑ y, ∑ u ∈ N p.1 y, w p.1 y u • atLevel L y (p.2 - n p.1 y u) := by
  classical
  have hfin : ∀ x y, {k | c x y k ≠ 0}.Finite := fun x y =>
    ((N x y).finite_toSet.image (n x y)).subset fun k hk => by
      obtain ⟨u, hu, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (show (∑ u ∈ N x y with n x y u = k, w x y u) ≠ 0 from hc x y k ▸ mem_ofPred.1 hk)
      exact ⟨u, (Finset.mem_filter.1 hu).1, (Finset.mem_filter.1 hu).2⟩
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring (Finsupp.ext fun ⟨y, k⟩ => ?_)
  obtain ⟨x, i⟩ := p
  have hval : ∀ y' u, atLevel L y' ((i : ℤ) - n x y' u) (y, k) =
      if y' = y ∧ n x y' u = i - k then 1 else 0 := by
    intro y' u
    unfold atLevel
    split_ifs with h h' h'
    · obtain ⟨rfl, h'⟩ := h'
      rw [show (⟨(i : ℤ) - n x y' u, h⟩ : L) = k from
        Subtype.ext (show (i : ℤ) - n x y' u = k by omega), Finsupp.single_eq_same]
    · refine Finsupp.single_eq_of_ne fun e => h' ⟨(congrArg Prod.fst e).symm, ?_⟩
      have := congrArg (fun q : G' × L => (q.2 : ℤ)) e
      simp only at this
      omega
    · exact absurd (show (i : ℤ) - n x y' u ∈ L by rw [h'.2, sub_sub_cancel]; exact k.2) h
    · rfl
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
    one_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, hval, smul_eq_mul]
  rw [levelMap_single_apply (isSummable_of_finite hfin L), one_mul, hc,
    Finset.sum_eq_single y (fun y' _ h => Finset.sum_eq_zero fun u _ => by simp [h]) (by simp),
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun u _ => by simp

end StatementNotions.ConstantStrips

end
