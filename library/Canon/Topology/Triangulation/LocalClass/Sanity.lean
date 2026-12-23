/-
Tests for the local class of a map from a glued space.
-/
import Canon.Lemmas.SingularHomology.RelativeChainClass
import Canon.Lemmas.SingularHomology.SurfaceClass
import Canon.Lemmas.Triangulation.OrderedGluingCycle
import Canon.Topology.Triangulation.LocalClass
import Canon.Topology.Triangulation.OrderedGluing.Sanity

/-!
# Tests for local classes

The class is that of the chain of the signed tetrahedra; it vanishes at points outside the image,
and for the identity of a glued space it is, at an interior point of a tetrahedron, the sign
times the class of that tetrahedron, which generates `H₃(Y, Y ∖ {y}) ≅ ℤ`. For the fold of the
double onto the tetrahedron the class is the sum of the two signs times the generator: the degree
is `2` or `0`. With the signs of an orientation the class is the image of the class of the cycle.
-/

namespace LocalClassSanity

open AlgebraicTopology SingularSubdivision Finsupp OrderedGluingSanity

variable (K : OrderedGluing) (ε : Fin K.numTet → ℤ) {Y : Type} [TopologicalSpace Y]
  (g : C(K.Space, Y)) (y : Y)

/-- The local class is the class of the chain of the images of the tetrahedra. -/
theorem localClass_eq : K.localClass ε g y =
    relativeClass ({y}ᶜ : Set Y) (∑ t, single (g.comp (K.simplexMap t)) (ε t)) := by
  rw [OrderedGluing.localClass, relativeClass, map_sum, relativeHomology.ofChain]
  congr 2
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← smul_single_one, map_zsmul, univChain_single]
  rfl

variable {K ε g y}

/-- The faces of the chain lie in the image of the boundaries of the tetrahedra. -/
theorem range_subset_of_mem_support
    (h : ∀ t (x : stdSimplex ℝ (Fin 4)), (∃ i, x.1 i = 0) → g (K.toSpace t x) ≠ y)
    (t : Fin K.numTet) (n : ℤ) :
    ∀ τ ∈ (sbdry Y 2 (single (g.comp (K.simplexMap t)) n)).support,
      Set.range τ ⊆ ({y}ᶜ : Set Y) := by
  classical
  intro τ hτ
  rw [← smul_single_one, map_zsmul, sbdry_single] at hτ
  obtain ⟨i, -, hi⟩ :=
    Finset.mem_biUnion.1 (Finsupp.support_finsetSum (Finsupp.support_smul hτ))
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset (Finsupp.support_smul hi))
  rintro _ ⟨x, rfl⟩
  refine h t _ ⟨i, ?_⟩
  show stdSimplex.map i.succAbove x i = 0
  simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne]

/-- At a point outside the image the class vanishes. -/
theorem localClass_eq_zero (hy : y ∉ Set.range g) : K.localClass ε g y = 0 := by
  classical
  rw [localClass_eq]
  have hb : ∀ τ ∈ (sbdry Y 2 (∑ t, single (g.comp (K.simplexMap t)) (ε t))).support,
      Set.range τ ⊆ ({y}ᶜ : Set Y) := fun τ hτ => by
    rw [map_sum] at hτ
    obtain ⟨t, -, ht⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hτ)
    exact range_subset_of_mem_support (fun _ _ _ h => hy ⟨_, h⟩) t (ε t) τ ht
  refine (relativeClass_eq_zero_iff _ hb).2 ⟨0, _, by rw [map_zero, zero_add], fun τ hτ => ?_⟩
  obtain ⟨t, -, ht⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hτ)
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset ht)
  rintro _ ⟨x, rfl⟩
  exact fun h => hy ⟨_, h⟩

/-- Tetrahedra mapped alike with signs adding up to zero have class zero: a fold has degree
zero. -/
theorem localClass_eq_zero_of_alike (K : OrderedGluing) (ε : Fin K.numTet → ℤ)
    (g : C(K.Space, stdSimplex ℝ (Fin 4))) (y : stdSimplex ℝ (Fin 4))
    (h : ∀ t, g.comp (K.simplexMap t) = ContinuousMap.id _) (hε : ∑ t, ε t = 0) :
    K.localClass ε g y = 0 := by
  rw [localClass_eq]
  simp only [h, ← Finsupp.single_finsetSum, hε, Finsupp.single_zero]
  exact (relativeClass_eq_zero_iff (0 : SChain (stdSimplex ℝ (Fin 4)) 3)
    (fun τ hτ => by simp at hτ)).2 ⟨0, 0, by simp, fun τ hτ => by simp at hτ⟩

/-- Interior points of tetrahedra are identified with nothing else. -/
theorem toSpace_eq_iff (K : OrderedGluing) (t t' : Fin K.numTet)
    (x x' : stdSimplex ℝ (Fin 4)) (hx : ∀ i, x.1 i ≠ 0) :
    K.toSpace t' x' = K.toSpace t x → t' = t ∧ x' = x := by
  intro h
  let P : Fin K.numTet × stdSimplex ℝ (Fin 4) → Prop := fun a => a = (t, x)
  have hP : ∀ a b, K.GlueStep a b → P a = P b := fun a b hab => by
    obtain ⟨i, j, hi, hj, -⟩ := glueStep_coord K a b hab
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · rw [show a = (t, x) from h] at hi
      exact absurd hi (hx i)
    · rw [show b = (t, x) from h] at hj
      exact absurd hj (hx j)
  have e : P (t', x') = P (t, x) := congrArg (Quot.lift P hP) h
  exact Prod.ext_iff.1 (show P (t', x') from e.symm ▸ rfl)

/-- The first tetrahedron of the double. -/
def first : Fin double.numTet := (0 : Fin 2)

/-- The second tetrahedron of the double. -/
def second : Fin double.numTet := (1 : Fin 2)

/-- The signs `1, -1`. -/
def signsPlus : Fin double.numTet → ℤ := (![1, -1] : Fin 2 → ℤ)

/-- The signs `-1, 1`. -/
def signsMinus : Fin double.numTet → ℤ := (![-1, 1] : Fin 2 → ℤ)

/-- For the identity of the double with the signs `1, -1` the class at an interior point of the
first tetrahedron is the class of that tetrahedron, and with the opposite signs its negative. -/
theorem localClass_double (x : stdSimplex ℝ (Fin 4)) (hx : ∀ i, x.1 i ≠ 0) :
    double.localClass signsPlus (ContinuousMap.id _) (double.toSpace first x) =
        relativeHomology.ofSimplex ℤ Set.univ ({double.toSpace first x}ᶜ : Set double.Space)
          (Set.subset_univ _) 3 (double.simplexMap first) ∧
      double.localClass signsMinus (ContinuousMap.id _) (double.toSpace first x) =
        -relativeHomology.ofSimplex ℤ Set.univ ({double.toSpace first x}ᶜ : Set double.Space)
          (Set.subset_univ _) 3 (double.simplexMap first) := by
  classical
  have h : ∀ t (u : stdSimplex ℝ (Fin 4)), (∃ i, u.1 i = 0) →
      (ContinuousMap.id _) (double.toSpace t u) ≠ double.toSpace first x := fun t u ⟨i, hi⟩ e => by
    obtain ⟨-, rfl⟩ := toSpace_eq_iff double first t x u hx e
    exact hx i hi
  have hz : ∀ n : ℤ, relativeClass ({double.toSpace first x}ᶜ : Set double.Space)
      (single ((ContinuousMap.id _).comp (double.simplexMap second)) n) = 0 := fun n => by
    refine (relativeClass_eq_zero_iff _ (range_subset_of_mem_support h second n)).2
      ⟨0, _, by rw [map_zero, zero_add], fun τ hτ => ?_⟩
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hτ)
    rintro _ ⟨u, rfl⟩ e
    exact absurd (toSpace_eq_iff double first second x u hx e).1
      (show (1 : Fin 2) ≠ 0 by decide)
  have hu : (Finset.univ : Finset (Fin double.numTet)) = {first, second} := by decide
  constructor
  · rw [localClass_eq, hu, Finset.sum_pair (show first ≠ second by decide),
      relativeClass_add _ _ (range_subset_of_mem_support h first _)
        (range_subset_of_mem_support h second _), hz, add_zero]
    exact relativeClass_single _ _
  · rw [localClass_eq, hu, Finset.sum_pair (show first ≠ second by decide),
      relativeClass_add _ _ (range_subset_of_mem_support h first _)
        (range_subset_of_mem_support h second _), hz, add_zero,
      show single ((ContinuousMap.id _).comp (double.simplexMap first))
        (signsMinus first) =
          (0 : SChain double.Space 3) - single ((ContinuousMap.id _).comp (double.simplexMap first)) 1
        from (Finsupp.single_neg _ _).trans (zero_sub _).symm,
      relativeClass_sub _ _ (fun τ hτ => by simp at hτ) (range_subset_of_mem_support h first _),
      relativeClass_single, (relativeClass_eq_zero_iff (0 : SChain double.Space 3)
        (fun τ hτ => by simp at hτ)).2 ⟨0, 0, by simp, fun τ hτ => by simp at hτ⟩, zero_sub]
    rfl

/-- The class of a multiple of one simplex with boundary in `B` is the multiple of its class. -/
theorem relativeClass_single_eq_smul {Z : Type} [TopologicalSpace Z] (B : Set Z)
    (σ : C(Splx 3, Z))
    (hσ : ∀ n : ℤ, ∀ τ ∈ (sbdry Z 2 (single σ n)).support, Set.range τ ⊆ B) (n : ℤ) :
    relativeClass B (single σ n) = n • relativeClass B (single σ 1) := by
  induction n using Int.induction_on with
  | zero =>
    rw [Finsupp.single_zero, zero_smul, (relativeClass_eq_zero_iff _ (fun τ hτ => by simp at hτ))]
    exact ⟨0, 0, by simp, fun τ hτ => by simp at hτ⟩
  | succ k ih =>
    rw [Finsupp.single_add, relativeClass_add _ _ (hσ _) (hσ _), ih]
    exact (add_one_zsmul _ _).symm
  | pred k ih =>
    rw [Finsupp.single_sub, relativeClass_sub _ _ (hσ _) (hσ _), ih]
    exact (sub_eq_add_neg _ _).trans (sub_one_zsmul _ _).symm

/-- For the identity of a glued space the class at an interior point of a tetrahedron is the sign
of that tetrahedron times its class. -/
theorem localClass_id (K : OrderedGluing) (ε : Fin K.numTet → ℤ) (t₀ : Fin K.numTet)
    (x : stdSimplex ℝ (Fin 4)) (hx : ∀ i, x.1 i ≠ 0) :
    K.localClass ε (ContinuousMap.id _) (K.toSpace t₀ x) =
      ε t₀ • relativeHomology.ofSimplex ℤ Set.univ ({K.toSpace t₀ x}ᶜ : Set K.Space)
        (Set.subset_univ _) 3 (K.simplexMap t₀) := by
  classical
  set B : Set K.Space := {K.toSpace t₀ x}ᶜ
  have h : ∀ t (u : stdSimplex ℝ (Fin 4)), (∃ i, u.1 i = 0) →
      (ContinuousMap.id _) (K.toSpace t u) ≠ K.toSpace t₀ x := fun t u ⟨i, hi⟩ e => by
    obtain ⟨-, rfl⟩ := toSpace_eq_iff K t₀ t x u hx e
    exact hx i hi
  have hb : ∀ t (n : ℤ), ∀ τ ∈
      (sbdry K.Space 2 (single ((ContinuousMap.id _).comp (K.simplexMap t)) n)).support,
      Set.range τ ⊆ B := range_subset_of_mem_support h
  have hsum : ∀ s : Finset (Fin K.numTet), ∀ τ ∈ (sbdry K.Space 2
      (∑ t ∈ s, single ((ContinuousMap.id _).comp (K.simplexMap t)) (ε t))).support,
      Set.range τ ⊆ B := fun s τ hτ => by
    rw [map_sum] at hτ
    obtain ⟨t, -, ht⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hτ)
    exact hb t (ε t) τ ht
  have hrest : relativeClass B (∑ t ∈ Finset.univ.erase t₀,
      single ((ContinuousMap.id _).comp (K.simplexMap t)) (ε t)) = 0 := by
    refine (relativeClass_eq_zero_iff _ (hsum _)).2
      ⟨0, _, by rw [map_zero, zero_add], fun τ hτ => ?_⟩
    obtain ⟨t, htm, ht⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hτ)
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset ht)
    rintro _ ⟨u, rfl⟩ e
    exact Finset.ne_of_mem_erase htm (toSpace_eq_iff K t₀ t x u hx e).1
  rw [localClass_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ t₀),
    relativeClass_add _ _ (hb t₀ _) (hsum _), hrest, add_zero, ← relativeClass_single]
  exact relativeClass_single_eq_smul _ _ (fun n => hb t₀ n) _

/-- There is an interior point at which an embedded tetrahedron with sign `1` of the identity of
a glued space has as class a generator of `H₃(Y, Y ∖ {y}) ≅ ℤ`; in particular the class is not
zero. -/
theorem exists_localClass_id_generator :
    ∃ b : stdSimplex ℝ (Fin 4), (∀ i, b.1 i ≠ 0) ∧
      ∀ (K : OrderedGluing) (ε : Fin K.numTet → ℤ) (t₀ : Fin K.numTet),
        Function.Injective (K.simplexMap t₀) → ε t₀ = 1 →
        Function.Bijective fun n : ℤ =>
          n • K.localClass ε (ContinuousMap.id _) (K.toSpace t₀ b) := by
  obtain ⟨b, hb, hgen⟩ :=
    AlgebraicTopology.relativeHomology.exists_bijective_smul_ofSimplex_of_mem_nhds.{0} 2
  refine ⟨b, hb, fun K ε t₀ hinj hε => ?_⟩
  rw [localClass_id K ε t₀ b hb, hε]
  simp only [one_smul]
  have : CompactSpace (stdSimplex ℝ (Fin 4)) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin 4))
  have hU : IsOpen {x : stdSimplex ℝ (Fin 4) | ∀ i, x.1 i ≠ 0} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_ne.preimage
      ((continuous_apply i).comp continuous_subtype_val)
  have himage : IsOpen (K.toSpace t₀ '' {x | ∀ i, x.1 i ≠ 0}) := by
    refine (isOpen_space_iff K _).2 fun t => ?_
    by_cases ht : t = t₀
    · subst ht
      convert hU using 1
      ext u
      exact ⟨fun ⟨v, hv, e⟩ => (toSpace_eq_iff K t t v u hv e.symm).2 ▸ hv,
        fun hu => ⟨u, hu, rfl⟩⟩
    · convert isOpen_empty using 1
      ext u
      exact iff_of_false (fun ⟨v, hv, e⟩ => ht (toSpace_eq_iff K t₀ t v u hv e.symm).1) id
  exact hgen (K.simplexMap t₀) ((K.simplexMap t₀).continuous.isClosedEmbedding hinj).isEmbedding
    (Filter.mem_of_superset (himage.mem_nhds ⟨b, hb, rfl⟩) (Set.image_subset_range _ _))

/-- The fold of the double onto the tetrahedron. -/
def fold : C(double.Space, stdSimplex ℝ (Fin 4)) where
  toFun := Quot.lift (fun a => a.2) fun a b h => by
    obtain ⟨i, hi, -, hb⟩ := h
    apply Subtype.ext
    funext j
    change ∀ k : Fin 3, b.2.1 (i.succAbove k) = a.2.1 (i.succAbove k) at hb
    by_cases hj : j = i
    · subst hj
      have ha' := a.2.2.2
      have hb' := b.2.2.2
      rw [Fin.sum_univ_succAbove _ j] at ha' hb'
      simp only [hb] at hb'
      linarith
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      exact (hb k).symm
  continuous_toFun := continuous_quot_lift _ continuous_snd

/-- For the identity of the double with the signs `1, -1` the class at some interior point of the
first tetrahedron is a generator of `H₃(Y, Y ∖ {y}) ≅ ℤ`. -/
theorem localClass_double_generator : ∃ y : double.Space,
    Function.Bijective fun n : ℤ => n • double.localClass signsPlus (ContinuousMap.id _) y := by
  obtain ⟨b, -, hgen⟩ := exists_localClass_id_generator
  exact ⟨double.toSpace first b, hgen double signsPlus first
    (Function.LeftInverse.injective (g := fold) fun _ => rfl) rfl⟩

/-- A map under which every tetrahedron covers the tetrahedron identically has at an interior
point the sum of the signs times a generator of `H₃(Δ, Δ ∖ {b}) ≅ ℤ`. -/
theorem localClass_alike_degree : ∃ b : stdSimplex ℝ (Fin 4), (∀ i, b.1 i ≠ 0) ∧
    Function.Bijective (fun n : ℤ => n • relativeHomology.ofSimplex ℤ Set.univ
      ({b}ᶜ : Set (stdSimplex ℝ (Fin 4))) (Set.subset_univ _) 3 (ContinuousMap.id _)) ∧
    ∀ (K : OrderedGluing) (ε : Fin K.numTet → ℤ) (g : C(K.Space, stdSimplex ℝ (Fin 4))),
      (∀ t, g.comp (K.simplexMap t) = ContinuousMap.id _) →
        K.localClass ε g b = (∑ t, ε t) • relativeHomology.ofSimplex ℤ Set.univ
          ({b}ᶜ : Set (stdSimplex ℝ (Fin 4))) (Set.subset_univ _) 3 (ContinuousMap.id _) := by
  classical
  obtain ⟨b, hb, hgen⟩ :=
    AlgebraicTopology.relativeHomology.exists_bijective_smul_ofSimplex_of_mem_nhds.{0} 2
  refine ⟨b, hb, hgen (ContinuousMap.id (stdSimplex ℝ (Fin 4))) Topology.IsEmbedding.id
    (by rw [ContinuousMap.coe_id, Set.range_id]; exact Filter.univ_mem), fun K ε g hid => ?_⟩
  have h : ∀ t (u : stdSimplex ℝ (Fin 4)), (∃ i, u.1 i = 0) → g (K.toSpace t u) ≠ b :=
    fun t u ⟨i, hi⟩ e => hb i (by
      rw [← show u = b from (DFunLike.congr_fun (hid t) u).symm.trans e]; exact hi)
  rw [localClass_eq]
  simp only [hid]
  rw [← Finsupp.single_finsetSum, ← relativeClass_single]
  rcases isEmpty_or_nonempty (Fin K.numTet) with _ | ⟨⟨t⟩⟩
  · rw [Fintype.sum_empty, Finsupp.single_zero, zero_smul,
      relativeClass_eq_zero_iff _ (fun τ hτ => by simp at hτ)]
    exact ⟨0, 0, by simp, fun τ hτ => by simp at hτ⟩
  · exact relativeClass_single_eq_smul _ _
      (fun n => by rw [← hid t]; exact range_subset_of_mem_support h t n) _

/-- The fold of the double onto the tetrahedron with the signs `ε` has degree `ε₀ + ε₁`: two for
the signs `1, 1` and zero for `1, -1`. -/
theorem localClass_fold : ∃ b : stdSimplex ℝ (Fin 4),
    Function.Bijective (fun n : ℤ => n • relativeHomology.ofSimplex ℤ Set.univ
      ({b}ᶜ : Set (stdSimplex ℝ (Fin 4))) (Set.subset_univ _) 3 (ContinuousMap.id _)) ∧
    ∀ ε : Fin double.numTet → ℤ, double.localClass ε fold b = (ε first + ε second) •
      relativeHomology.ofSimplex ℤ Set.univ
        ({b}ᶜ : Set (stdSimplex ℝ (Fin 4))) (Set.subset_univ _) 3 (ContinuousMap.id _) := by
  obtain ⟨b, -, hbij, h⟩ := localClass_alike_degree
  refine ⟨b, hbij, fun ε => ?_⟩
  rw [h double ε fold fun _ => rfl, show (Finset.univ : Finset (Fin double.numTet)) =
    {first, second} by decide, Finset.sum_pair (show first ≠ second by decide)]

/-- With the signs of an orientation the class is the image, in the homology at `y`, of the
homology class of the cycle of the signed tetrahedra. -/
theorem localClass_eq_fromAbsolute (K : OrderedGluing) {ε : Fin K.numTet → ℤ}
    (hε : K.IsOrientation ε) {Y : Type} [TopologicalSpace Y] (g : C(K.Space, Y)) (y : Y) :
    sbdry Y 2 (∑ t, single (g.comp (K.simplexMap t)) (ε t)) = 0 ∧
      K.localClass ε g y =
        (relativeHomology.fromAbsolute ℤ Set.univ ({y}ᶜ : Set Y) (Set.subset_univ _) 3).hom
          (cycleClass ℤ (singularChainComplexB ℤ (Set.univ : Set Y)) 3
            (univChain Y 3 (∑ t, single (g.comp (K.simplexMap t)) (ε t)))) := by
  have hbd := OrderedGluing.sbdry_sum_eq_zero hε g (fun t => g.comp (K.simplexMap t))
    fun _ _ => rfl
  refine ⟨hbd, ?_⟩
  rw [localClass_eq, relativeHomology.fromAbsolute_cycleClass ℤ _ _ _ _ _
    ((isCycle_succ_iff ℤ _ _).2 (by rw [d_univChain, hbd, map_zero]))]
  rfl

end LocalClassSanity
