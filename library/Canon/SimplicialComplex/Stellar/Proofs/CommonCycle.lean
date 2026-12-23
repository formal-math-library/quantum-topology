import Canon.Bridge.Proofs.DouglasReutter.Pachner.CommonCycle

/-!
# The cycle of a common subdivision of two oriented complexes

A piecewise linear homeomorphism of complexes carries a chain of top dimension to another when the
values of the two differ by the sign of the homeomorphism wherever it is affine from one simplex
into another.  On a common subdivision, a cycle that choices in the carriers push to the first chain
is then pushed to the second by choices in the carriers on the other side.  The signs are compared
at a generic point.

## Main definitions and results

* `FurtherNotions.OrientedPL.CarriesChain`: chains carried by a homeomorphism.
* `FurtherNotions.OrientedPL.push_eq_of_carriesChain`: the cycle of a common subdivision.
-/

open Function Set Matrix Canon.Stellar
open DouglasReutter.SingularPachner (closedSimplex_mono)

namespace FurtherNotions.OrientedPL

variable {d : ℕ} {V W : Type*}

/-- The coordinates of a combination of points at a tuple of vertices. -/
theorem vecMul_coordinates (p : Fin (d + 1) → V → ℝ) (t : Fin (d + 1) → V)
    (a : Fin (d + 1) → ℝ) :
    vecMul a (Matrix.of fun i j => p i (t j)) = (∑ i, a i • p i) ∘ t := by
  funext j
  simp [vecMul, dotProduct, Finset.sum_apply]

/-- A map of the vertices of a simplex extends affinely if it does in terms of the vertices. -/
theorem affine_on_simplex {U E F : Type*} [DecidableEq U] [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {s : Fin (d + 1) → U} (hs : Injective s) (g : E → F) (p : U → E)
    (h : ∀ a : U → ℝ, (∀ x ∈ Finset.univ.image s, 0 ≤ a x) →
      ∑ x ∈ Finset.univ.image s, a x = 1 →
        g (∑ x ∈ Finset.univ.image s, a x • p x) = ∑ x ∈ Finset.univ.image s, a x • g (p x))
    (w : Fin (d + 1) → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    g (∑ i, w i • p (s i)) = ∑ i, w i • g (p (s i)) := by
  have ha : ∀ i, Function.extend s w 0 (s i) = w i := fun i => hs.extend_apply _ _ i
  have h' := h (Function.extend s w 0) (fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact (ha i).symm ▸ hw i)
    (by rw [Finset.sum_image hs.injOn]; simpa only [ha] using hw1)
  rw [Finset.sum_image hs.injOn, Finset.sum_image hs.injOn] at h'
  simpa only [ha] using h'

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}

omit [Fintype V] [DecidableEq V] in
/-- The faces of a complex and the empty set are closed under subsets. -/
theorem isLowerSet_insert_empty (K : AbstractSimplicialComplex V) : IsLowerSet (baseFaces K) := by
  intro s t hts hs
  by_cases ht : t.Nonempty
  · exact Or.inr ((K.isRelLowerSet_faces (hs.resolve_left (ht.mono hts).ne_empty)).2 hts ht)
  · exact Or.inl (Finset.not_nonempty_iff_eq_empty.1 ht)

/-- The homeomorphism `g` carries the chain `z` to the chain `z'`: when points in a simplex of `K`
have their images in a simplex of `L` and `g` is affine on their hull, then the values of the two
chains at the simplices differ by the sign of `g` there. -/
def CarriesChain (g : Canon.PLHomeomorph K L) (z : (Fin (d + 1) → V) →₀ ℤ)
    (z' : (Fin (d + 1) → W) →₀ ℤ) : Prop :=
  ∀ (u : Fin (d + 1) → V) (t : Fin (d + 1) → W) (p : Fin (d + 1) → V → ℝ),
    Injective u → Injective t → Finset.univ.image u ∈ K.faces → Finset.univ.image t ∈ L.faces →
    (∀ i, p i ∈ Canon.closedSimplex (Finset.univ.image u)) →
    (∀ i, g.toFun (p i) ∈ Canon.closedSimplex (Finset.univ.image t)) →
    (∀ a : Fin (d + 1) → ℝ, (∀ i, 0 ≤ a i) → ∑ i, a i = 1 →
      g.toFun (∑ i, a i • p i) = ∑ i, a i • g.toFun (p i)) →
    (Matrix.of fun i j => p i (u j)).det ≠ 0 →
    (Matrix.of fun i j => g.toFun (p i) (t j)).det ≠ 0 →
      z u * (SignType.sign (Matrix.of fun i j => p i (u j)).det : ℤ) =
        z' t * (SignType.sign (Matrix.of fun i j => g.toFun (p i) (t j)).det : ℤ)

omit [Fintype V] in
/-- The faces that contain an interior point of a top simplex. -/
theorem eq_image_of_pos {M : Finset V} (hM : M.card ≤ d + 1) {u : Fin (d + 1) → V}
    (hu : Injective u) {x : V → ℝ} (hx : ∀ v ∉ M, x v = 0) (hpos : ∀ j, 0 < x (u j)) :
    M = Finset.univ.image u :=
  (eq_image_or_exists_notMem hM hu).resolve_right fun ⟨j, hj⟩ => (hpos j).ne' (hx _ hj)

omit [DecidableEq V] in
/-- A combination of points of a closed simplex vanishes away from it. -/
theorem sum_smul_apply_eq_zero {M : Finset V} {p : Fin (d + 1) → V → ℝ}
    (hp : ∀ i, p i ∈ Canon.closedSimplex M) (a : Fin (d + 1) → ℝ) :
    ∀ v ∉ M, (∑ i, a i • p i) v = 0 := fun v hv => by
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => by simp [(hp i).2 v hv]

omit [Fintype V] in
/-- Functions that vanish away from a simplex are determined by their values at its vertices. -/
theorem eq_of_comp_eq {u : Fin (d + 1) → V} {x y : V → ℝ}
    (hx : ∀ v ∉ Finset.univ.image u, x v = 0) (hy : ∀ v ∉ Finset.univ.image u, y v = 0)
    (h : x ∘ u = y ∘ u) : x = y := by
  funext v
  by_cases hv : v ∈ Finset.univ.image u
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
    exact congrFun h j
  · rw [hx v hv, hy v hv]

omit [DecidableEq V] in
/-- The sum of the coordinates of a combination of points with sum `1`. -/
theorem sum_sum_smul_apply {p : Fin (d + 1) → V → ℝ} (hp : ∀ i, ∑ v, p i v = 1)
    (a : Fin (d + 1) → ℝ) : ∑ v, (∑ i, a i • p i) v = ∑ i, a i := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, hp, mul_one]

/-- **The two signs of one simplex.**  At corresponding generic interior points of two top
simplices, the signs of points on whose hull the homeomorphism is affine differ as the chains
do. -/
theorem mul_degreeAt_eq {g : Canon.PLHomeomorph K L} {z : (Fin (d + 1) → V) →₀ ℤ}
    {z' : (Fin (d + 1) → W) →₀ ℤ} (hz : CarriesChain g z z')
    {p : Fin (d + 1) → V → ℝ} {M : Finset V} {N : Finset W} (hMK : M ∈ K.faces)
    (hMd : M.card ≤ d + 1) (hNd : N.card ≤ d + 1) (hpM : ∀ i, p i ∈ Canon.closedSimplex M)
    (hpN : ∀ i, g.toFun (p i) ∈ Canon.closedSimplex N)
    (haff : ∀ a : Fin (d + 1) → ℝ, (∀ i, 0 ≤ a i) → ∑ i, a i = 1 →
      g.toFun (∑ i, a i • p i) = ∑ i, a i • g.toFun (p i))
    {u : Fin (d + 1) → V} {t : Fin (d + 1) → W} (hu : Injective u) (ht : Injective t)
    (huK : Finset.univ.image u ∈ K.faces) (htL : Finset.univ.image t ∈ L.faces)
    {x : V → ℝ} (hx : x ∈ Canon.closedSimplex (Finset.univ.image u)) (hxpos : ∀ j, 0 < x (u j))
    (hy : g.toFun x ∈ Canon.closedSimplex (Finset.univ.image t))
    (hypos : ∀ j, 0 < g.toFun x (t j))
    {S T : Set (Fin (d + 1) → ℝ)} (hS : IsGenericFor S (x ∘ u))
    (hT : IsGenericFor T (g.toFun x ∘ t))
    (hpS : ∀ i, p i ∘ u ∈ S) (hpT : ∀ i, g.toFun (p i) ∘ t ∈ T) :
    z u * degreeAt (x ∘ u) (Matrix.of fun i j => p i (u j)) =
      z' t * degreeAt (g.toFun x ∘ t) (Matrix.of fun i j => g.toFun (p i) (t j)) := by
  -- a positive combination of the images is the image of `x` exactly when that of the points is `x`
  have hback : ∀ a : Fin (d + 1) → ℝ, (∀ i, 0 < a i) →
      vecMul a (Matrix.of fun i j => g.toFun (p i) (t j)) = g.toFun x ∘ t →
        ∑ i, a i • p i = x := by
    intro a ha h
    rw [vecMul_coordinates (fun i => g.toFun (p i))] at h
    have hN : N = Finset.univ.image t := eq_image_of_pos hNd ht
      (sum_smul_apply_eq_zero hpN a) fun j => (hypos j).trans_eq (congrFun h j).symm
    have h' := eq_of_comp_eq (hN ▸ sum_smul_apply_eq_zero hpN a) hy.2 h
    have ha1 : ∑ i, a i = 1 := by
      rw [← sum_sum_smul_apply (fun i => (hpN i).1.2) a, h', hy.1.2]
    rw [← haff a (fun i => (ha i).le) ha1] at h'
    refine g.leftInvOn.injOn (mem_iUnion₂.2 ⟨M, hMK, ?_, sum_smul_apply_eq_zero hpM a⟩)
      (mem_iUnion₂.2 ⟨_, huK, hx⟩) h'
    exact (convex_stdSimplex ℝ V).sum_mem (fun i _ => (ha i).le) ha1 fun i _ => (hpM i).1
  have hforth : ∀ a : Fin (d + 1) → ℝ, (∀ i, 0 < a i) →
      vecMul a (Matrix.of fun i j => p i (u j)) = x ∘ u →
        vecMul a (Matrix.of fun i j => g.toFun (p i) (t j)) = g.toFun x ∘ t := by
    intro a ha h
    rw [vecMul_coordinates] at h
    have hM : M = Finset.univ.image u := eq_image_of_pos hMd hu
      (sum_smul_apply_eq_zero hpM a) fun j => (hxpos j).trans_eq (congrFun h j).symm
    have h' := eq_of_comp_eq (hM ▸ sum_smul_apply_eq_zero hpM a) hx.2 h
    rw [vecMul_coordinates (fun i => g.toFun (p i)), ← haff a (fun i => (ha i).le), h']
    rw [← sum_sum_smul_apply (fun i => (hpM i).1.2) a, h', hx.1.2]
  by_cases hex : ∃ a : Fin (d + 1) → ℝ, (∀ i, 0 < a i) ∧
      vecMul a (Matrix.of fun i j => g.toFun (p i) (t j)) = g.toFun x ∘ t
  swap
  · have hex' : ¬ ∃ a : Fin (d + 1) → ℝ, (∀ i, 0 < a i) ∧
        vecMul a (Matrix.of fun i j => p i (u j)) = x ∘ u :=
      fun ⟨a, ha, h⟩ => hex ⟨a, ha, hforth a ha h⟩
    rw [degreeAt, degreeAt, if_neg hex, if_neg hex', mul_zero, mul_zero]
  obtain ⟨a, ha, haL⟩ := hex
  have hax := hback a ha haL
  have haK : vecMul a (Matrix.of fun i j => p i (u j)) = x ∘ u := by
    rw [vecMul_coordinates, hax]
  have hM : M = Finset.univ.image u := eq_image_of_pos hMd hu
    (sum_smul_apply_eq_zero hpM a) fun j => hax ▸ hxpos j
  have hN : N = Finset.univ.image t := eq_image_of_pos hNd ht
    (sum_smul_apply_eq_zero hpN a) fun j => by
      rw [vecMul_coordinates (fun i => g.toFun (p i))] at haL
      exact (hypos j).trans_eq (congrFun haL j).symm
  rw [degreeAt, degreeAt, if_pos ⟨a, ha, haK⟩, if_pos ⟨a, ha, haL⟩]
  exact hz u t p hu ht huK htL (hM ▸ hpM) (hN ▸ hpN) haff
    (det_ne_zero_of_isGenericFor hS hpS haK) (det_ne_zero_of_isGenericFor hT hpT haL)

/-- A continuous function whose values are among those of finitely many others agrees with one of
them on an open set. -/
theorem exists_isOpen_eqOn {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} {a : ι → X → Y} {A : Set ι} (hA : A.Finite) {O : Set X} (hO : IsOpen O)
    (hne : O.Nonempty) (hf : ContinuousOn f O) (ha : ∀ i ∈ A, ContinuousOn (a i) O)
    (h : ∀ x ∈ O, ∃ i ∈ A, f x = a i x) :
    ∃ i ∈ A, ∃ R ⊆ O, IsOpen R ∧ R.Nonempty ∧ EqOn f (a i) R := by
  induction A, hA using Set.Finite.induction_on generalizing O with
  | empty =>
    obtain ⟨x, hx⟩ := hne
    simpa using h x hx
  | @insert i A _ _ ih =>
    by_cases hi : EqOn f (a i) O
    · exact ⟨i, mem_insert _ _, O, subset_rfl, hO, hne, hi⟩
    obtain ⟨x, hx, hfx⟩ : ∃ x ∈ O, f x ≠ a i x := by simpa [EqOn] using hi
    have hle : O ∩ {x | f x ≠ a i x} ⊆ O := inter_subset_left
    obtain ⟨j, hj, R, hR, h'⟩ := ih (O := O ∩ {x | f x ≠ a i x})
      ((hf.prodMk (ha i (mem_insert _ _))).isOpen_inter_preimage hO
        isClosed_diagonal.isOpen_compl) ⟨x, hx, hfx⟩ (hf.mono hle)
      (fun j hj => (ha j (mem_insert_of_mem _ hj)).mono hle) fun y hy => by
        obtain ⟨j, rfl | hj, hjy⟩ := h y hy.1
        exacts [(hy.2 hjy).elim, ⟨j, hj, hjy⟩]
    exact ⟨j, mem_insert_of_mem _ hj, R, hR.trans hle, h'⟩

/-- **Corresponding generic points.**  Every top simplex of the second complex has a top simplex of
the first such that, for any finite sets of vectors, interior points of the two correspond and are
generic. -/
theorem exists_corresponding_points (g : Canon.PLHomeomorph K L)
    (hK : ∀ M ∈ K.faces, M.card ≤ d + 1) {t : Fin (d + 1) → W} (ht : Injective t)
    (htL : Finset.univ.image t ∈ L.faces) :
    ∃ u : Fin (d + 1) → V, Injective u ∧ Finset.univ.image u ∈ K.faces ∧
      ∀ S T : Set (Fin (d + 1) → ℝ), S.Finite → T.Finite → ∃ x : V → ℝ,
        x ∈ Canon.closedSimplex (Finset.univ.image u) ∧ (∀ j, 0 < x (u j)) ∧
        g.toFun x ∈ Canon.closedSimplex (Finset.univ.image t) ∧ (∀ j, 0 < g.toFun x (t j)) ∧
        IsGenericFor S (x ∘ u) ∧ IsGenericFor T (g.toFun x ∘ t) := by
  -- the coordinates of the simplex, and the projection of positive vectors to it
  let ι : (Fin (d + 1) → ℝ) →ₗ[ℝ] (W → ℝ) :=
    Fintype.linearCombination ℝ fun j => Pi.single (t j) 1
  let σ : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ := ∑ j, LinearMap.proj j
  let ν : (Fin (d + 1) → ℝ) → W → ℝ := fun z => (σ z)⁻¹ • ι z
  let O : Set (Fin (d + 1) → ℝ) := {z | ∀ j, 0 < z j}
  have hι : ∀ z j, ι z (t j) = z j := fun z j => by
    simp [ι, Fintype.linearCombination_apply, Finset.sum_apply, Pi.single_apply, ht.eq_iff]
  have hι0 : ∀ z, ∀ v ∉ Finset.univ.image t, ι z v = 0 := fun z v hv => by
    simp only [ι, Fintype.linearCombination_apply, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Pi.smul_apply, Pi.single_eq_of_ne, smul_zero]
    exact fun h => hv (h ▸ Finset.mem_image_of_mem t (Finset.mem_univ j))
  have hσ : ∀ z ∈ O, 0 < σ z := fun z hz => by
    simpa [σ] using Finset.sum_pos (fun j _ => hz j) Finset.univ_nonempty
  have hν : ∀ z ∈ O, ν z ∈ Canon.closedSimplex (Finset.univ.image t) := fun z hz => by
    refine ⟨⟨fun v => ?_, ?_⟩, fun v hv => by simp [ν, hι0 z v hv]⟩
    · by_cases hv : v ∈ Finset.univ.image t
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
        exact mul_nonneg (inv_pos.2 (hσ z hz)).le ((hι z j).symm ▸ (hz j).le)
      · simp [ν, hι0 z v hv]
    · simp only [ν, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image t))
        fun v _ hv => hι0 z v hv, Finset.sum_image fun a _ b _ h => ht h]
      simp only [hι]
      rw [← inv_mul_cancel₀ (hσ z hz).ne']
      simp [σ]
  have hνL : MapsTo ν O (Canon.geometricRealization L) := fun z hz =>
    mem_iUnion₂.2 ⟨_, htL, hν z hz⟩
  have hO : IsOpen O := by
    simp only [O, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
  have hνc : ContinuousOn ν O := fun z hz =>
    ((σ.continuous_of_finiteDimensional.continuousAt.inv₀ (hσ z hz).ne').smul
      ι.continuous_of_finiteDimensional.continuousAt).continuousWithinAt
  -- a region where the inverse homeomorphism is affine
  obtain ⟨U, hU, A, hA, hUA⟩ := g.isPiecewiseAffineOn_inv.2 (ν fun _ => 1)
    (hνL fun _ => one_pos)
  obtain ⟨O', hO'U, hO', h1⟩ := mem_nhds_iff.1
    (hO.nhdsWithin_eq (a := fun _ => 1) (fun _ => one_pos) ▸
      (hνc _ fun _ => one_pos).tendsto_nhdsWithin hνL hU)
  obtain ⟨a, -, R, hRO, hR, ⟨z₁, hz₁⟩, hRa⟩ := exists_isOpen_eqOn hA (f := g.invFun ∘ ν)
    (a := fun (a : (W → ℝ) →ᴬ[ℝ] (V → ℝ)) => a ∘ ν) (hO.inter hO') ⟨_, fun _ => one_pos, h1⟩
    (g.isPiecewiseAffineOn_inv.1.comp (hνc.mono inter_subset_left)
      (hνL.mono_left inter_subset_left))
    (fun a _ => a.continuous.comp_continuousOn (hνc.mono inter_subset_left))
    fun z hz => hUA _ (hO'U hz.2)
  let M : (Fin (d + 1) → ℝ) →ₗ[ℝ] (V → ℝ) :=
    a.contLinear.toLinearMap ∘ₗ ι + σ.smulRight (a 0)
  have hM : ∀ z ∈ R, g.invFun (ν z) = (σ z)⁻¹ • M z := fun z hz => by
    refine (hRa hz).trans ((congrFun a.decomp (ν z)).trans ?_)
    simp [M, ν, smul_smul, (hσ z (hRO hz).1).ne']
  have hsumM : ∀ z ∈ R, ∑ v, M z v = σ z := fun z hz => by
    obtain ⟨s, -, h⟩ := mem_iUnion₂.1 (g.mapsTo_inv (hνL (hRO hz).1))
    have h := h.1.2
    rw [hM z hz] at h
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h
    exact (inv_mul_eq_one₀ (hσ z (hRO hz).1).ne').1 h |>.symm
  have hMinj : Injective M := by
    refine (injective_iff_map_eq_zero M).2 fun e he => ?_
    have hcont : Continuous fun ε : ℝ => z₁ + ε • e := by fun_prop
    obtain ⟨ε, hε, hεR⟩ : ∃ ε : ℝ, ε ≠ 0 ∧ z₁ + ε • e ∈ R := by
      have h := (hcont.tendsto 0).eventually (hR.mem_nhds (by simpa using hz₁))
      obtain ⟨ε, hε, hε'⟩ := (h.filter_mono nhdsWithin_le_nhds |>.and
        (eventually_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ))).exists
      exact ⟨ε, hε', hε⟩
    have hMe : M (z₁ + ε • e) = M z₁ := by rw [map_add, map_smul, he, smul_zero, add_zero]
    have hσe : σ (z₁ + ε • e) = σ z₁ := by rw [← hsumM _ hεR, ← hsumM _ hz₁, hMe]
    have h : ν (z₁ + ε • e) = ν z₁ := g.rightInvOn.injOn (hνL (hRO hεR).1) (hνL (hRO hz₁).1)
      (by rw [hM _ hεR, hM _ hz₁, hMe, hσe])
    simp only [ν, hσe] at h
    funext j
    have hj := congrFun (smul_right_injective _ (inv_ne_zero (hσ z₁ (hRO hz₁).1).ne') h) (t j)
    simpa [hι, hε] using hj
  -- the simplex of the first complex
  obtain ⟨z₀, hz₀, hz₀v⟩ := exists_mem_forall_notMem
    (fun v : V => LinearMap.ker (LinearMap.proj v ∘ₗ M)) hR ⟨z₁, hz₁⟩
  obtain ⟨s₀, hs₀, hsupp⟩ := mem_iUnion₂.1 (g.mapsTo_inv (hνL (hRO hz₀).1))
  have hout : ∀ v ∉ s₀, ∀ z, M z v = 0 := fun v hv z => by
    by_contra h
    refine hz₀v v (fun htop => h (LinearMap.congr_fun (LinearMap.ker_eq_top.1 htop) z)) ?_
    have h' := hsupp.2 v hv
    rw [hM z₀ hz₀] at h'
    exact (mul_eq_zero.1 h').resolve_left (inv_ne_zero (hσ z₀ (hRO hz₀).1).ne')
  have hcard : s₀.card = d + 1 := by
    refine le_antisymm (hK _ hs₀) ?_
    let Ms : (Fin (d + 1) → ℝ) →ₗ[ℝ] (s₀ → ℝ) :=
      LinearMap.funLeft ℝ ℝ (Subtype.val : s₀ → V) ∘ₗ M
    have : Injective Ms := fun a b h => hMinj (funext fun v => by
      by_cases hv : v ∈ s₀
      · exact congrFun h ⟨v, hv⟩
      · rw [hout v hv, hout v hv])
    simpa using LinearMap.finrank_le_finrank_of_injective this
  obtain ⟨u, hu, rfl⟩ : ∃ u : Fin (d + 1) → V, Injective u ∧ Finset.univ.image u = s₀ := by
    refine ⟨fun i => ((s₀.equivFinOfCardEq hcard).symm i : s₀),
      Subtype.val_injective.comp (Equiv.injective _), Finset.ext fun v => ?_⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ Subtype.coe_prop _,
      fun hv => ⟨s₀.equivFinOfCardEq hcard ⟨v, hv⟩, by rw [Equiv.symm_apply_apply]⟩⟩
  let Mu : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) := LinearMap.funLeft ℝ ℝ u ∘ₗ M
  have hMu : Surjective Mu := by
    refine LinearMap.injective_iff_surjective.1 fun a b h => hMinj (funext fun v => ?_)
    by_cases hv : v ∈ Finset.univ.image u
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
      exact congrFun h j
    · rw [hout v hv, hout v hv]
  refine ⟨u, hu, hs₀, fun S T hS hT => ?_⟩
  -- a generic point
  have := hS.to_subtype
  have := hT.to_subtype
  obtain ⟨z, hzR, hzW⟩ := exists_mem_forall_notMem
    (Sum.elim (fun v : Fin d → T => Submodule.span ℝ (Set.range fun i => (v i : Fin (d + 1) → ℝ)))
      (Sum.elim (fun v : Fin d → S =>
          (Submodule.span ℝ (Set.range fun i => (v i : Fin (d + 1) → ℝ))).comap Mu)
        fun j : Fin (d + 1) => LinearMap.ker (LinearMap.proj j ∘ₗ Mu))) hR ⟨z₁, hz₁⟩
  have hspan : ∀ v : Fin d → Fin (d + 1) → ℝ, Submodule.span ℝ (Set.range v) ≠ ⊤ := fun v h => by
    have hle := finrank_range_le_card (R := ℝ) v
    rw [Set.finrank, h, finrank_top] at hle
    simp at hle
  have hz := inv_ne_zero (hσ z (hRO hzR).1).ne'
  have hgz : g.toFun (g.invFun (ν z)) = ν z := g.rightInvOn (hνL (hRO hzR).1)
  obtain ⟨s, hs, hMs⟩ := mem_iUnion₂.1 (g.mapsTo_inv (hνL (hRO hzR).1))
  have hx : ∀ v, g.invFun (ν z) v = (σ z)⁻¹ * M z v := fun v => congrFun (hM z hzR) v
  refine ⟨g.invFun (ν z), ⟨hMs.1, fun v hv => by rw [hx, hout v hv, mul_zero]⟩, fun j => ?_,
    by rw [hgz]; exact hν z (hRO hzR).1, fun j => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · refine (hMs.1.1 (u j)).lt_of_ne' fun h => hzW (Sum.inr (Sum.inr j)) (fun htop => ?_) ?_
    · obtain ⟨a, ha⟩ := hMu (Pi.single j 1)
      have := LinearMap.congr_fun (LinearMap.ker_eq_top.1 htop) a
      simp [LinearMap.comp_apply, ha] at this
    · exact (mul_eq_zero.1 ((hx _).symm.trans h)).resolve_left hz
  · rw [hgz]
    exact mul_pos (inv_pos.2 (hσ z (hRO hzR).1)) ((hι z j).symm ▸ (hRO hzR).1 j)
  · rw [show g.invFun (ν z) ∘ u = (σ z)⁻¹ • Mu z from funext fun j => hx _,
      Submodule.smul_mem_iff _ hz]
    exact hzW (Sum.inr (Sum.inl fun i => ⟨v i, hv i⟩)) fun h => hspan v <| by
      rw [← Submodule.map_comap_eq_of_surjective hMu (Submodule.span ℝ (Set.range v))]
      exact (congrArg (Submodule.map Mu) h).trans
        ((Submodule.map_top Mu).trans (LinearMap.range_eq_top.2 hMu))
  · rw [hgz, show ν z ∘ t = (σ z)⁻¹ • z from funext fun j => congrArg _ (hι z j),
      Submodule.smul_mem_iff _ hz]
    exact hzW (Sum.inl fun i => ⟨v i, hv i⟩) (hspan v)

/-- **The cycle of a common subdivision.**  Let a homeomorphism carry a chain with values `±1` to a
cycle with values `±1`, and let `A` be a common subdivision.  A cycle of `A` that choices in the
carriers push to the first chain is pushed to the second on the other side. -/
theorem push_eq_of_carriesChain {g : Canon.PLHomeomorph K L} {z : (Fin (d + 1) → V) →₀ ℤ}
    {z' : (Fin (d + 1) → W) →₀ ℤ} (hg : CarriesChain g z z')
    (hK : ∀ M ∈ baseFaces K, M.card ≤ d + 1) (hL : ∀ M ∈ baseFaces L, M.card ≤ d + 1)
    (hz : ∀ u, Injective u → Finset.univ.image u ∈ K.faces → z u * z u = 1)
    (hz' : ∀ t, Injective t → Finset.univ.image t ∈ L.faces → z' t * z' t = 1)
    (hz'L : IsCycle (baseFaces L) z') {A : Set (Finset (Label V))} {r : Label V → Label W}
    {p : Label V → V → ℝ} (hA : Carried carrier (baseFaces K) A)
    (hB : Carried (carrier ∘ r) (baseFaces L) A)
    (hp : ∀ x ∈ verts A, p x ∈ Canon.closedSimplex (carrier x) ∧
      g.toFun (p x) ∈ Canon.closedSimplex (carrier (r x)))
    (hlin : ∀ s ∈ A, ∀ a : Label V → ℝ, (∀ x ∈ s, 0 ≤ a x) → ∑ x ∈ s, a x = 1 →
      g.toFun (∑ x ∈ s, a x • p x) = ∑ x ∈ s, a x • g.toFun (p x))
    {c : (Fin (d + 1) → Label V) →₀ ℤ} (hc : IsCycle A c) {φ : Label V → V}
    (hφ : ∀ x, φ x ∈ carrier x) (hcz : push φ c = z) {ψ : Label W → W}
    (hψ : ∀ x, ψ x ∈ carrier x) : push ψ (push r c) = z' := by
  classical
  rw [push_push]
  have hverts : ∀ s ∈ c.support, ∀ i, s i ∈ verts A := fun s hs i =>
    ⟨_, hc.image_mem s hs, Finset.mem_image_of_mem s (Finset.mem_univ i)⟩
  have hps : ∀ s ∈ c.support, ∀ i, p (s i) ∈ Canon.closedSimplex (carrier (s i)) :=
    fun s hs i => (hp _ (hverts s hs i)).1
  have hqs : ∀ s ∈ c.support, ∀ i, g.toFun (p (s i)) ∈ Canon.closedSimplex ((carrier ∘ r) (s i)) :=
    fun s hs i => (hp _ (hverts s hs i)).2
  have hw : IsCycle (baseFaces L) (push (ψ ∘ r) c) := by
    refine (hc.push _ (K := Set.univ) fun _ _ => trivial).mono fun w hw => ?_
    obtain ⟨s, hs, rfl⟩ := exists_of_mem_support_push hw
    refine isLowerSet_insert_empty L (fun v hv => ?_) (hc.biUnion_car_mem hB hs)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hψ _⟩
  refine Finsupp.ext fun t => ?_
  by_cases ht : Injective t ∧ Finset.univ.image t ∈ L.faces
  swap
  · have hzero : ∀ {w : (Fin (d + 1) → W) →₀ ℤ}, IsCycle (baseFaces L) w → w t = 0 :=
      fun {w} hw => Finsupp.notMem_support_iff.1 fun h => ht ⟨hw.injective_of_mem_support h,
        (hw.image_mem t h).resolve_left (Finset.univ_nonempty.image _).ne_empty⟩
    rw [hzero hw, hzero hz'L]
  obtain ⟨ht, htL⟩ := ht
  obtain ⟨u, hu, huK, hgen⟩ := exists_corresponding_points g
    (fun M hM => hK M (Or.inr hM)) ht htL
  let T := c.support.biUnion fun s => Finset.univ.image s
  have hT : ∀ s ∈ c.support, ∀ i, s i ∈ T := fun s hs i =>
    Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_image_of_mem s (Finset.mem_univ i)⟩
  obtain ⟨x, hx, hxpos, hy, hypos, hgx, hgy⟩ := hgen
    ((fun x => p x ∘ u) '' T ∪ Set.range fun v : V => (Pi.single v 1 : V → ℝ) ∘ u)
    ((fun x => g.toFun (p x) ∘ t) '' T ∪ Set.range fun v : W => (Pi.single v 1 : W → ℝ) ∘ t)
    ((T.finite_toSet.image _).union (Set.finite_range _))
    ((T.finite_toSet.image _).union (Set.finite_range _))
  have hface : ∀ s ∈ c.support, (Finset.univ.biUnion fun i => carrier (s i)) ∈ K.faces :=
    fun s hs => (hc.biUnion_car_mem hA hs).resolve_left fun h =>
      Finset.notMem_empty _ (h ▸ Finset.mem_biUnion.2 ⟨0, Finset.mem_univ 0, hφ (s 0)⟩)
  -- the two degrees
  have hdegK := hc.degreeSum_carried hA hK (isLowerSet_insert_empty K) hφ hps hu hgx hxpos
    (fun s hs i => Or.inl ⟨s i, hT s hs i, rfl⟩) fun v => Or.inr ⟨v, rfl⟩
  have hdegL := hc.degreeSum_carried hB hL (isLowerSet_insert_empty L) (φ := ψ ∘ r)
    (q := fun x => g.toFun (p x)) (fun x => hψ (r x)) hqs ht hgy hypos
    (fun s hs i => Or.inl ⟨s i, hT s hs i, rfl⟩) fun v => Or.inr ⟨v, rfl⟩
  have hsum : z u * degreeSum c (fun x => p x ∘ u) (x ∘ u) =
      z' t * degreeSum c (fun x => g.toFun (p x) ∘ t) (g.toFun x ∘ t) := by
    simp only [degreeSum, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have h := mul_degreeAt_eq hg (p := fun i => p (s i)) (hface s hs)
      (hK _ (hc.biUnion_car_mem hA hs)) (hL _ (hc.biUnion_car_mem hB hs))
      (fun i => closedSimplex_mono (Finset.subset_biUnion_of_mem (fun i => carrier (s i))
        (Finset.mem_univ i)) (hps s hs i))
      (fun i => closedSimplex_mono (Finset.subset_biUnion_of_mem (fun i => (carrier ∘ r) (s i))
        (Finset.mem_univ i)) (hqs s hs i))
      (affine_on_simplex (hc.injective_of_mem_support hs) g.toFun p
        (hlin _ (hc.image_mem s hs))) hu ht huK htL hx hxpos hy hypos hgx hgy
      (fun i => Or.inl ⟨s i, hT s hs i, rfl⟩) fun i => Or.inl ⟨s i, hT s hs i, rfl⟩
    calc z u * (c s * degreeAt (x ∘ u) (rowsAt (fun x => p x ∘ u) s))
        = c s * (z u * degreeAt (x ∘ u) (rowsAt (fun x => p x ∘ u) s)) := by ring
      _ = c s * (z' t * degreeAt (g.toFun x ∘ t) (rowsAt (fun x => g.toFun (p x) ∘ t) s)) := by
        congr 1
      _ = _ := by ring
  rw [hdegK, hdegL, hcz] at hsum
  refine mul_left_cancel₀ (Int.natCast_ne_zero.2 (Nat.factorial_ne_zero (d + 1))) ?_
  linear_combination z' t * hsum.symm + (Nat.factorial (d + 1) : ℤ) * z' t * hz u hu huK -
    (Nat.factorial (d + 1) : ℤ) * (push (ψ ∘ r) c) t * hz' t ht htL

end FurtherNotions.OrientedPL
