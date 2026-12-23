import Canon.StringNet.KirillovComparison
import Canon.StringNet.Transition
import Canon.StringNet.VertexMove.Sanity
import Canon.Lemmas.CombinatorialMap.DualPeriod
import Canon.Lemmas.StringNet.GroundStates
import Canon.Lemmas.StringNet.SourceRoots

/-!
# Tests for the comparison maps from the ground space of the Levin–Wen model

Tests of `StringNet.kirillovComparison`, the pair of the map `Φ_Δ` from the ground space `G_Δ`
of the Levin–Wen model on the 1-skeleton of a cell decomposition `Δ` to the string-net space of
the closed surface and of the map `Ψ_Δ = κ ∘ Φ_Δ` to the Turaev–Viro space, with its helpers
`StringNet.levinWenHamiltonian`, `StringNet.groundSpace`, `StringNet.groundSpaceToClosed` and
`StringNet.closedEquivTuraevViro`.

* The Hamiltonian and the ground space. Read on string nets, the Hamiltonian is the sum of the
  operators `1 - B_p`; its eigenvalues are natural numbers, at most the number of faces, so
  that its kernel, the ground space, is the eigenspace of the lowest eigenvalue. The ground
  space consists of the vectors whose string net every plaquette operator fixes, and it is the
  Turaev–Viro space of the dual decomposition.
* The map `Φ_Δ`. It is a linear isomorphism (Kirillov, Theorem 3.9 and Lemma 5.3), so an
  automorphism of the ground space that it does not see is the identity, and the class of the
  graph coloured by any state is the image of the projection of that state to the ground
  space; on a tensor product of vertex colours this is the class of the coloured graph
  times the square roots of the dimensions of the labels. The square roots are fixed as in the
  source, `1` for the unit object and the same for dual objects; such roots exist, and another
  choice of them moves the ground space and the map by signs.
* The maps `κ` and `Ψ_Δ`. The inverse of `κ` takes a vector of the Turaev–Viro space to the
  class of its string net, so `Ψ_Δ` is the inclusion of the ground space in the Turaev–Viro
  space; it is a linear isomorphism.
* Two decompositions. Along a sequence of moves between the dual decompositions there is an
  isomorphism `T` of the ground spaces with `Φ_Δ' ∘ T = Φ_Δ` and `Ψ_Δ' ∘ T = Ψ_Δ`, read through
  the identifications of the string-net spaces and of the Turaev–Viro spaces that the moves
  give: a ground state `x` has a partner `T x` whose image under `Φ_Δ'` is the class of every
  string net that the moves relate to the string net of `x`, and `Ψ_Δ' (T x)` is the image of
  `Ψ_Δ x` under the state sum of the cylinder, multiplied by `D` for every face of `Δ` and by
  `D⁻¹` for every face of `Δ'`. No other isomorphism has this property, moves that relate every
  string net to itself give the identity, and the isomorphisms of two sequences of moves compose
  to that of the two together.
* Values. For the decomposition of the sphere whose dual has one vertex and a loop, the
  Hamiltonian is zero, the ground space is the whole Hilbert space, a line, and `Φ_Δ` maps it
  onto the string-net space of the sphere, a line. For the decomposition whose dual has two
  vertices joined by two edges the ground space is a line as well, and for the graded vector
  spaces of a nontrivial finite group the Hamiltonian is not zero and the ground space is a
  proper subspace of the Hilbert space.
-/

namespace StringNet

namespace KirillovComparisonSanity

open CategoryTheory MonoidalCategory TensorCat CombinatorialMapB
open VertexMoveSanity (GlobalDimRoot)

universe w v u t

/-- The square roots of the dimensions of the simple objects as the source fixes them, `1` for
the unit object and the same for dual objects, written out in the tests only by this name. -/
abbrev NormalisedDimRoots (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] [IsFusion k C] :
    Type (max w u) :=
  {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    r (SimpleClass.unit k C) = 1 ∧ ∀ i, r (SimpleClass.dual k i) = r i}

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (Δ : CombinatorialMapB D V E F) (o : Orientation Δ.dual)
  (base : V → D) (hbase : ∀ v, Δ.dual.face (base v) = v)
  (r : NormalisedDimRoots k C)

/-! ### The Hamiltonian and the ground space -/

/-- The Hamiltonian, read on string nets, is the sum over the faces `p` of the decomposition of
the operators `1 - B_p`. -/
theorem dualGraphMap_levinWenHamiltonian (x : labelSumSpace k C Δ.dual o base) :
    puncturedDualGraphMap k Δ.dual o ⟨base, hbase⟩ ⟨r.1, r.2.1, r.2.2.2⟩
        (levinWenHamiltonian k Δ o base r hbase x) =
      (∑ᶠ p : F, (1 - plaquette k (C := C) Δ.dual o base p))
        (puncturedDualGraphMap k Δ.dual o ⟨base, hbase⟩ ⟨r.1, r.2.1, r.2.2.2⟩ x) := by
  unfold levinWenHamiltonian
  rw [LinearEquiv.conj_apply_apply]
  exact LinearEquiv.apply_symm_apply
    (LinearEquiv.ofBijective
        (puncturedDualGraphMap k Δ.dual o ⟨base, hbase⟩ ⟨r.1, r.2.1, r.2.2.2⟩) _) _

/-- The ground space is the space of the states whose string net lies in the image of the
plaquette operator of every face. -/
theorem groundSpace_eq_comap_iInf_range_plaquette :
    groundSpace k Δ o base r hbase =
      (⨅ p : F, LinearMap.range (plaquette k (C := C) Δ.dual o base p)).comap
        (puncturedDualGraphMap k Δ.dual o ⟨base, hbase⟩ ⟨r.1, r.2.1, r.2.2.2⟩) := by
  have hπ := bijective_weightedDualGraphMap k Δ.dual o base hbase r.1
    fun i => ne_zero_of_sq_smul_id_eq_dim k (r.2.1 i)
  ext x
  rw [Submodule.mem_comap, ← ker_finsum_one_sub_plaquette k Δ.dual o base hbase,
    LinearMap.mem_ker, ← dualGraphMap_levinWenHamiltonian k Δ o base hbase r x]
  unfold groundSpace
  rw [LinearMap.mem_ker]
  exact ⟨fun h => by rw [h, map_zero], fun h => hπ.1 (h.trans (map_zero _).symm)⟩

/-- The ground space consists of the vectors whose string net is fixed by the plaquette
operator of every face of the decomposition. -/
theorem mem_groundSpace_iff (x : labelSumSpace k C Δ.dual o base) :
    x ∈ groundSpace k Δ o base r hbase ↔
      ∀ p : F, plaquette k Δ.dual o base p (
          puncturedDualGraphMap k Δ.dual o ⟨base, hbase⟩ ⟨r.1, r.2.1, r.2.2.2⟩ x) =
        puncturedDualGraphMap k Δ.dual o ⟨base, hbase⟩ ⟨r.1, r.2.1, r.2.2.2⟩ x := by
  rw [groundSpace_eq_comap_iInf_range_plaquette, Submodule.mem_comap, Submodule.mem_iInf]
  exact forall_congr' fun p => LinearMap.IsIdempotentElem.mem_range_iff
    (isIdempotentElem_plaquette k Δ.dual o base hbase p)

/-- The ground space of the Levin–Wen model on the 1-skeleton of a cell decomposition is the
Turaev–Viro space of the dual decomposition. -/
theorem groundSpace_eq_turaevViroSpace :
    groundSpace k Δ o base r hbase = turaevViroSpace k Δ.dual o ⟨base, hbase⟩ r :=
  (groundSpace_eq_comap_iInf_range_plaquette k Δ o base hbase r).trans
    (comap_iInf_range_plaquette k Δ.dual o base hbase ⟨r.1, r.2.1⟩)

/-- The state sum of the cylinder over the dual decomposition projects the Hilbert space to the
ground space. -/
theorem cylinderStateSum_apply_mem_groundSpace (x : labelSumSpace k C Δ.dual o base) :
    cylinderStateSum k Δ.dual o ⟨base, hbase⟩
          ⟨r.1, r.2.1, r.2.2.2⟩ x ∈ groundSpace k Δ o base r hbase := by
  rw [groundSpace_eq_turaevViroSpace k Δ o base hbase r]
  exact LinearMap.mem_range_self _ x

/-- The ground space is not zero exactly when the string-net space of the closed surface is
not zero. -/
theorem groundSpace_ne_bot_iff :
    groundSpace k Δ o base r hbase ≠ ⊥ ↔ Nontrivial (closedSpace k C Δ.dual o base) := by
  rw [groundSpace_eq_turaevViroSpace k Δ o base hbase r]
  exact (not_congr LinearMap.range_eq_bot).trans
    (weightedCylinderSum_ne_zero_iff k Δ.dual o base hbase r.1
      fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i))

/-- The domain of the comparison maps: a state `x` of the Hilbert space is a ground state, and
then `Φ_Δ` sends it to the class of its string net, exactly when the plaquette operator of
every face of the decomposition fixes its string net. -/
theorem exists_kirillovComparison_fst_eq_iff (x : labelSumSpace k C Δ.dual o base) :
    (∃ y : groundSpace k Δ o base r hbase, (y : labelSumSpace k C Δ.dual o base) = x ∧
        (kirillovComparison k Δ o base r hbase).1 y =
          toClosed k C Δ.dual o base (
              puncturedDualGraphMap k Δ.dual o ⟨base, hbase⟩ ⟨r.1, r.2.1, r.2.2.2⟩ x)) ↔
      ∀ p : F, plaquette k Δ.dual o base p (
          puncturedDualGraphMap k Δ.dual o ⟨base, hbase⟩ ⟨r.1, r.2.1, r.2.2.2⟩ x) =
        puncturedDualGraphMap k Δ.dual o ⟨base, hbase⟩ ⟨r.1, r.2.1, r.2.2.2⟩ x := by
  rw [← mem_groundSpace_iff k Δ o base hbase r]
  exact ⟨fun ⟨y, hy, _⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl, rfl⟩⟩

/-- The ground space is the eigenspace of the lowest eigenvalue of the Hamiltonian: an
eigenvalue of the Hamiltonian is a natural number, at most the number of faces of the
decomposition, and the eigenvectors of the eigenvalue `0` are the states on which the
comparison map `Φ_Δ` is defined. -/
theorem exists_natCast_eq_and_eq_zero_iff_of_levinWenHamiltonian_apply_eq_smul {μ : k}
    {x : labelSumSpace k C Δ.dual o base} (hx : x ≠ 0)
    (h : levinWenHamiltonian k Δ o base r hbase x = μ • x) :
    (∃ n : ℕ, n ≤ Nat.card F ∧ μ = n) ∧
      (μ = 0 ↔ ∃ y : groundSpace k Δ o base r hbase,
        (y : labelSumSpace k C Δ.dual o base) = x ∧
        (kirillovComparison k Δ o base r hbase).1 y =
          toClosed k C Δ.dual o base (
              puncturedDualGraphMap k Δ.dual o ⟨base, hbase⟩ ⟨r.1, r.2.1, r.2.2.2⟩ x)) := by
  classical
  have hπ := bijective_weightedDualGraphMap k Δ.dual o base hbase r.1
    fun i => ne_zero_of_sq_smul_id_eq_dim k (r.2.1 i)
  have hfinF : Finite F := Finite.of_surjective Δ.dual.vert Δ.dual.vert_surjective
  let _ : Fintype F := Fintype.ofFinite F
  refine ⟨?_, fun hμ => ⟨⟨x, ?_⟩, rfl, rfl⟩, fun ⟨y, hy, _⟩ => ?_⟩
  · have h1 := congrArg (puncturedDualGraphMap k Δ.dual o ⟨base, hbase⟩ ⟨r.1, r.2.1, r.2.2.2⟩) h
    rw [dualGraphMap_levinWenHamiltonian, map_smul, finsum_eq_sum_of_fintype,
      LinearMap.sum_apply] at h1
    obtain ⟨n, hn, hμ⟩ := LinearMap.exists_natCast_eq_of_sum_apply_eq_smul
      (fun p : F => 1 - plaquette k (C := C) Δ.dual o base p) Finset.univ
      (fun p _ => IsIdempotentElem.one_sub (isIdempotentElem_plaquette k Δ.dual o base hbase p))
      (fun p _ q _ => (Commute.one_left _).sub_left
        ((Commute.one_right _).sub_right (commute_plaquette k Δ.dual o base p q)))
      μ (puncturedDualGraphMap k Δ.dual o ⟨base, hbase⟩ ⟨r.1, r.2.1, r.2.2.2⟩ x)
      (fun h0 => hx (hπ.1 (h0.trans (map_zero _).symm))) h1
    exact ⟨n, by rwa [Nat.card_eq_fintype_card], hμ⟩
  · unfold groundSpace
    rw [LinearMap.mem_ker, h, hμ, zero_smul]
  · have hmem : x ∈ groundSpace k Δ o base r hbase := hy ▸ y.2
    unfold groundSpace at hmem
    rw [LinearMap.mem_ker, h] at hmem
    exact (smul_eq_zero.1 hmem).resolve_right hx

/-! ### The map to the string-net space -/

/-- The first comparison map is `Φ_Δ`: a ground state goes to the class, in the string-net
space of the closed surface, of the graph on the 1-skeleton that it colours. -/
theorem kirillovComparison_fst_apply (x : groundSpace k Δ o base r hbase) :
    (kirillovComparison k Δ o base r hbase).1 x =
      toClosed k C Δ.dual o base
          (puncturedDualGraphMap k Δ.dual o ⟨base, hbase⟩ ⟨r.1, r.2.1, r.2.2.2⟩ x) :=
  rfl

/-- The second comparison map is `Ψ_Δ = κ ∘ Φ_Δ`, the first one followed by the isomorphism of
Kirillov. -/
theorem kirillovComparison_snd_apply (x : groundSpace k Δ o base r hbase) :
    (kirillovComparison k Δ o base r hbase).2 x =
      closedEquivTuraevViro k Δ o base r hbase ((kirillovComparison k Δ o base r hbase).1 x) :=
  rfl

/-- The map `Φ_Δ`, in the form of its helper, is a linear isomorphism. -/
theorem bijective_groundSpaceToClosed :
    Function.Bijective (groundSpaceToClosed k Δ o base r hbase) := by
  refine LinearMap.bijective_domRestrict_of_bijOn _ ?_
  rw [groundSpace_eq_turaevViroSpace k Δ o base hbase r]
  exact bijOn_toClosed_comp_weightedDualGraphMap k Δ.dual o base hbase ⟨r.1, r.2.1⟩

/-- **The map `Φ_Δ` is a linear isomorphism** (Kirillov, Theorem 3.9 (3) with Lemma 5.3). -/
theorem bijective_kirillovComparison_fst :
    Function.Bijective (kirillovComparison k Δ o base r hbase).1 :=
  bijective_groundSpaceToClosed k Δ o base hbase r

/-- The isomorphism `T = Φ_Δ⁻¹ ∘ Φ_Δ` of the ground space of one decomposition is the
identity: an automorphism of the ground space that does not change the classes of the string
nets is the identity. -/
theorem eq_refl_of_kirillovComparison_fst_comp (T : groundSpace k Δ o base r hbase ≃ₗ[k]
      groundSpace k Δ o base r hbase)
    (hT : ∀ x, (kirillovComparison k Δ o base r hbase).1 (T x) =
      (kirillovComparison k Δ o base r hbase).1 x) :
    T = LinearEquiv.refl k _ :=
  LinearEquiv.ext fun x => (bijective_kirillovComparison_fst k Δ o base hbase r).1 (hT x)

/-- The state sum of the cylinder projects any state of the Hilbert space to a ground state,
and the image under `Φ_Δ` of this ground state is the class of the graph coloured by the
state. -/
theorem kirillovComparison_fst_cylinderStateSum (x : labelSumSpace k C Δ.dual o base) :
    ∃ y : groundSpace k Δ o base r hbase,
      (y : labelSumSpace k C Δ.dual o base) = cylinderStateSum k Δ.dual o ⟨base, hbase⟩
          ⟨r.1, r.2.1, r.2.2.2⟩ x ∧
      (kirillovComparison k Δ o base r hbase).1 y =
        toClosed k C Δ.dual o base (
            puncturedDualGraphMap k Δ.dual o ⟨base, hbase⟩ ⟨r.1, r.2.1, r.2.2.2⟩ x) :=
  ⟨⟨_, cylinderStateSum_apply_mem_groundSpace k Δ o base hbase r x⟩, rfl,
    LinearMap.congr_fun (toClosed_comp_weightedDualGraphMap_comp_weightedCylinderSum k Δ.dual o
      base hbase r.1 fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)) x⟩

/-- The value of `Φ_Δ` on the ground state of a labelled lattice state: for a labelling `l` of
the edges and morphisms `ψ v` at the vertices, the projection to the ground space of their
tensor product goes to the class of the graph on the 1-skeleton coloured by the representatives
of `l` and by `ψ`, times the product over the edges of the square roots of the dimensions of
the labels. -/
theorem kirillovComparison_fst_cylinderStateSum_labelIncl (l : E → SimpleClass C)
    (ψ : ∀ v : V, 𝟙_ C ⟶ boundaryWord Δ.dual o base (fun e => (l e).out) v) :
    ∃ y : groundSpace k Δ o base r hbase,
      (y : labelSumSpace k C Δ.dual o base) = cylinderStateSum k Δ.dual o ⟨base, hbase⟩
          ⟨r.1, r.2.1, r.2.2.2⟩
        (labelIncl k C Δ.dual o base l (labelTprod k Δ.dual o base l ψ)) ∧
      (kirillovComparison k Δ o base r hbase).1 y = (∏ᶠ e, r.1 (l e)) •
        toClosed k C Δ.dual o base (mk k Δ.dual o base (fun e => (l e).out) ψ) := by
  obtain ⟨y, hy, hΦ⟩ := kirillovComparison_fst_cylinderStateSum k Δ o base hbase r
    (labelIncl k C Δ.dual o base l (labelTprod k Δ.dual o base l ψ))
  refine ⟨y, hy, hΦ.trans ?_⟩
  rw [← map_smul]
  exact congrArg _ (weightedDualGraphMap_labelIncl_labelTprod r.1 l ψ)

/-- The orientation of the edges, the first darts at the vertices and the square roots, with
which the Hilbert space is written, are harmless: the ground spaces for two choices are
isomorphic. -/
theorem nonempty_linearEquiv_groundSpace (o' : Orientation Δ.dual) (base' : V → D)
    (hbase' : ∀ v, Δ.dual.face (base' v) = v)
    (r' : NormalisedDimRoots k C) :
    Nonempty (groundSpace k Δ o base r hbase ≃ₗ[k] groundSpace k Δ o' base' r' hbase') := by
  rw [groundSpace_eq_turaevViroSpace k Δ o base hbase r,
    groundSpace_eq_turaevViroSpace k Δ o' base' hbase' r']
  exact nonempty_linearEquiv_range_cylinderStateSum k Δ.dual o base hbase ⟨r.1, r.2.1⟩ o' base'
    hbase' ⟨r'.1, r'.2.1⟩

/-- The choice of the square roots is harmless: for two choices `r` and `r'` of square roots of
the dimensions, an automorphism of the Hilbert space that multiplies the summand of every
labelling by a sign carries the ground space for `r'` onto the ground space for `r` and the map
`Φ_Δ` for `r'` to the map for `r`. -/
theorem exists_linearEquiv_groundSpaceToClosed_eq
    (r' : NormalisedDimRoots k C) :
    ∃ T : labelSumSpace k C Δ.dual o base ≃ₗ[k] labelSumSpace k C Δ.dual o base,
      (∀ (l : E → SimpleClass C) (x : labelSpace k C Δ.dual o base l),
        T (labelIncl k C Δ.dual o base l x) = labelIncl k C Δ.dual o base l x ∨
          T (labelIncl k C Δ.dual o base l x) = -labelIncl k C Δ.dual o base l x) ∧
      ∃ hT : ∀ x, x ∈ groundSpace k Δ o base r' hbase ↔ T x ∈ groundSpace k Δ o base r hbase,
        ∀ x : groundSpace k Δ o base r' hbase,
          groundSpaceToClosed k Δ o base r hbase ⟨T x, (hT x).1 x.2⟩ =
            groundSpaceToClosed k Δ o base r' hbase x := by
  obtain ⟨T, hT, hπ⟩ := exists_weightedDualGraphMap_eq_comp_of_sq_eq (M := Δ.dual) (o := o)
    (base := base) r.1 r'.1 (fun i => ne_zero_of_sq_smul_id_eq_dim k (r.2.1 i)) fun i =>
      (sq_eq_scalarDim_of_smul_id_eq_dim k (r'.2.1 i)).trans
        (sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)).symm
  have hπ' : ∀ x, puncturedDualGraphMap k Δ.dual o ⟨base, hbase⟩ ⟨r.1, r.2.1, r.2.2.2⟩ (T x) =
      puncturedDualGraphMap k Δ.dual o ⟨base, hbase⟩ ⟨r'.1, r'.2.1, r'.2.2.2⟩ x :=
    fun x => (LinearMap.congr_fun hπ x).symm
  refine ⟨T, hT, fun x => ?_, fun x => ?_⟩
  · rw [groundSpace_eq_comap_iInf_range_plaquette, groundSpace_eq_comap_iInf_range_plaquette,
      Submodule.mem_comap, Submodule.mem_comap, hπ']
  · exact congrArg (toClosed k C Δ.dual o base) (hπ' x)

/-- The choice of the square roots of the dimensions is harmless for `Φ_Δ`: for two choices `r`
and `r'`, an automorphism `T` of the Hilbert space that multiplies the summand of every
labelling by a sign carries every ground state `x` for `r'` to a ground state for `r` with the
same image under `Φ_Δ`. -/
theorem exists_linearEquiv_kirillovComparison_fst_eq
    (r' : NormalisedDimRoots k C) :
    ∃ T : labelSumSpace k C Δ.dual o base ≃ₗ[k] labelSumSpace k C Δ.dual o base,
      (∀ (l : E → SimpleClass C) (x : labelSpace k C Δ.dual o base l),
        T (labelIncl k C Δ.dual o base l x) = labelIncl k C Δ.dual o base l x ∨
          T (labelIncl k C Δ.dual o base l x) = -labelIncl k C Δ.dual o base l x) ∧
      ∀ x : groundSpace k Δ o base r' hbase, ∃ y : groundSpace k Δ o base r hbase,
        (y : labelSumSpace k C Δ.dual o base) = T x ∧
        (kirillovComparison k Δ o base r hbase).1 y =
          (kirillovComparison k Δ o base r' hbase).1 x := by
  obtain ⟨T, hT, hmem, hΦ⟩ := exists_linearEquiv_groundSpaceToClosed_eq k Δ o base hbase r r'
  exact ⟨T, hT, fun x => ⟨⟨T x, (hmem x).1 x.2⟩, rfl, hΦ x⟩⟩

/-! ### The map to the Turaev–Viro space -/

/-- The inverse of `κ` is the map of Kirillov's Theorem 5.1: a vector of the Turaev–Viro space
goes to the class of its string net. -/
theorem closedEquivTuraevViro_symm_apply (y : turaevViroSpace k Δ.dual o ⟨base, hbase⟩ r) :
    (closedEquivTuraevViro k Δ o base r hbase).symm y =
      toClosed k C Δ.dual o base
          (puncturedDualGraphMap k Δ.dual o ⟨base, hbase⟩ ⟨r.1, r.2.1, r.2.2.2⟩ y) :=
  rfl

/-- The isomorphism `κ` takes the class of the graph coloured by a state of the Hilbert space
to the projection of the state to the Turaev–Viro space. -/
theorem closedEquivTuraevViro_toClosed_dualGraphMap (x : labelSumSpace k C Δ.dual o base) :
    (closedEquivTuraevViro k Δ o base r hbase
        (toClosed k C Δ.dual o base (
            puncturedDualGraphMap k Δ.dual o ⟨base, hbase⟩ ⟨r.1, r.2.1, r.2.2.2⟩ x)) :
      labelSumSpace k C Δ.dual o base) = cylinderStateSum k Δ.dual o ⟨base, hbase⟩
          ⟨r.1, r.2.1, r.2.2.2⟩ x := by
  have h : closedEquivTuraevViro k Δ o base r hbase
      (toClosed k C Δ.dual o base
          (puncturedDualGraphMap k Δ.dual o ⟨base, hbase⟩ ⟨r.1, r.2.1, r.2.2.2⟩ x)) =
      ⟨_, LinearMap.mem_range_self (cylinderStateSum k Δ.dual o ⟨base, hbase⟩
          ⟨r.1, r.2.1, r.2.2.2⟩) x⟩ := by
    rw [← LinearEquiv.eq_symm_apply, closedEquivTuraevViro_symm_apply]
    exact (LinearMap.congr_fun (toClosed_comp_weightedDualGraphMap_comp_weightedCylinderSum k
      Δ.dual o base hbase r.1 fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)) x).symm
  exact congrArg Subtype.val h

/-- The isomorphism `κ` inverts the map of Kirillov's Theorem 5.1: the class of the string net
of `Ψ_Δ y` is `Φ_Δ y`. -/
theorem kirillovComparison_fst_eq_toClosed_snd (y : groundSpace k Δ o base r hbase) :
    (kirillovComparison k Δ o base r hbase).1 y =
      toClosed k C Δ.dual o base
          (puncturedDualGraphMap k Δ.dual o ⟨base, hbase⟩ ⟨r.1, r.2.1, r.2.2.2⟩
        ((kirillovComparison k Δ o base r hbase).2 y : labelSumSpace k C Δ.dual o base)) :=
  ((closedEquivTuraevViro k Δ o base r hbase).symm_apply_apply _).symm

/-- **The map `Ψ_Δ` is the inclusion of the ground space in the Turaev–Viro space**: the ground
space is the Turaev–Viro space of the dual decomposition, and the isomorphism of Kirillov
inverts the map that sends a vector of that space to the class of its string net. -/
theorem coe_kirillovComparison_snd (x : groundSpace k Δ o base r hbase) :
    ((kirillovComparison k Δ o base r hbase).2 x : labelSumSpace k C Δ.dual o base) = x := by
  have hmem : (x : labelSumSpace k C Δ.dual o base)
      ∈ turaevViroSpace k Δ.dual o ⟨base, hbase⟩ r := by
    rw [← groundSpace_eq_turaevViroSpace k Δ o base hbase r]
    exact x.2
  have h : (kirillovComparison k Δ o base r hbase).2 x = ⟨x, hmem⟩ :=
    (LinearEquiv.eq_symm_apply (closedEquivTuraevViro k Δ o base r hbase)).1 rfl
  exact congrArg Subtype.val h

/-- **The map `Ψ_Δ` is a linear isomorphism.** -/
theorem bijective_kirillovComparison_snd :
    Function.Bijective (kirillovComparison k Δ o base r hbase).2 :=
  (closedEquivTuraevViro k Δ o base r hbase).bijective.comp
    (bijective_groundSpaceToClosed k Δ o base hbase r)

end Fusion

/-! ### Two cell decompositions -/

section Transition

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  (Δ : CombinatorialMapB D V E F) (o : Orientation Δ.dual) (s : V → D)
  (h : ∀ v, Δ.dual.face (s v) = v)
  (Δ' : CombinatorialMapB D' V' E' F') (o' : Orientation Δ'.dual) (s' : V' → D')
  (h' : ∀ v, Δ'.dual.face (s' v) = v)
  (r : NormalisedDimRoots k C)
  (Dg : GlobalDimRoot k C)

/-- **The comparison maps of two cell decompositions agree.** Let the decompositions dual to
`Δ` and `Δ'`, with first darts `s` and `s'` at the vertices, be joined by a sequence of
elementary moves, with `f` the state sum of the cylinder between them, in the normalisation of
Balsam and Kirillov with the square root `D` of the sum of the squares of the dimensions, and
`R` the relation that the moves give between the string nets, which identifies their classes in
the string-net space of the closed surface. Then the map `T` that sends a ground state `x` to
`f x`, multiplied by `D` for every face of `Δ` and by `D⁻¹` for every face of `Δ'`, is an
isomorphism of the ground spaces, and `Φ_Δ' (T x)` is the class of every string net that the
moves relate to the string net of `x`: through this identification of the string-net spaces,
`T = Φ_Δ'⁻¹ ∘ Φ_Δ` and `Φ_Δ' ∘ T = Φ_Δ`; and `Ψ_Δ' ∘ T = T ∘ Ψ_Δ`, since the maps `Ψ` are the
inclusions of the ground spaces in the Turaev–Viro spaces, which `T` identifies. -/
theorem exists_linearEquiv_groundSpace_of_isTransition
    {f : labelSumSpace k C Δ.dual o s →ₗ[k] labelSumSpace k C Δ'.dual o' s'}
    {R : space k C Δ.dual o s → space k C Δ'.dual o' s' → Prop}
    (ht : IsTransition k ⟨r.1, r.2.1, r.2.2.2⟩ Dg Δ.dual o ⟨s, h⟩ Δ'.dual o' ⟨s', h'⟩ f R) :
    ∃ T : groundSpace k Δ o s r h ≃ₗ[k] groundSpace k Δ' o' s' r h',
      ∀ x : groundSpace k Δ o s r h,
      (∀ b, R (puncturedDualGraphMap k Δ.dual o ⟨s, h⟩ ⟨r.1, r.2.1, r.2.2.2⟩ x) b →
        (kirillovComparison k Δ' o' s' r h').1 (T x) = toClosed k C Δ'.dual o' s' b) ∧
      (T x : labelSumSpace k C Δ'.dual o' s') =
        (Dg.1 ^ Nat.card F / Dg.1 ^ Nat.card F') • f (x : labelSumSpace k C Δ.dual o s) := by
  obtain ⟨Tc, hR, hx⟩ :=
    ht.exists_linearEquiv_forall_mem_range k ⟨r.1, r.2.1, r.2.2.2⟩ Dg Δ.dual o ⟨s, h⟩
  let eΦ := LinearEquiv.ofBijective _ (bijective_groundSpaceToClosed k Δ o s h r)
  let eΦ' := LinearEquiv.ofBijective _ (bijective_groundSpaceToClosed k Δ' o' s' h' r)
  have hT : ∀ x, groundSpaceToClosed k Δ' o' s' r h' (((eΦ.trans Tc).trans eΦ'.symm) x) =
      Tc (groundSpaceToClosed k Δ o s r h x) := fun x => eΦ'.apply_symm_apply _
  refine ⟨(eΦ.trans Tc).trans eΦ'.symm, fun x => ⟨fun b hb => (hT x).trans (hR _ b hb), ?_⟩⟩
  obtain ⟨hf, hfx⟩ := hx x
    ((SetLike.ext_iff.1 (groundSpace_eq_turaevViroSpace k Δ o s h r) _).1 x.2)
  have hy : (Dg.1 ^ Nat.card F * Dg.1⁻¹ ^ Nat.card F') • f x ∈
      groundSpace k Δ' o' s' r h' := by
    rw [groundSpace_eq_turaevViroSpace k Δ' o' s' h' r]
    exact Submodule.smul_mem _ _ hf
  have hTy : ((eΦ.trans Tc).trans eΦ'.symm) x = ⟨_, hy⟩ :=
    (bijective_groundSpaceToClosed k Δ' o' s' h' r).1 ((hT x).trans hfx.symm)
  rw [hTy, div_eq_mul_inv, ← inv_pow]

/-- **The condition `Φ_Δ' ∘ T = Φ_Δ` determines `T`.** Along a sequence of moves between the dual
decompositions only one isomorphism of the ground spaces sends every ground state `x` to a ground
state whose image under `Φ_Δ'` is the class of the string nets related to the string net of
`x`. -/
theorem linearEquiv_groundSpace_unique
    {f : labelSumSpace k C Δ.dual o s →ₗ[k] labelSumSpace k C Δ'.dual o' s'}
    {R : space k C Δ.dual o s → space k C Δ'.dual o' s' → Prop}
    (ht : IsTransition k ⟨r.1, r.2.1, r.2.2.2⟩ Dg Δ.dual o ⟨s, h⟩ Δ'.dual o' ⟨s', h'⟩ f R)
    {T T' : groundSpace k Δ o s r h ≃ₗ[k] groundSpace k Δ' o' s' r h'}
    (hT : ∀ (x : groundSpace k Δ o s r h) b,
      R (puncturedDualGraphMap k Δ.dual o ⟨s, h⟩ ⟨r.1, r.2.1, r.2.2.2⟩ x) b →
        (kirillovComparison k Δ' o' s' r h').1 (T x) = toClosed k C Δ'.dual o' s' b)
    (hT' : ∀ (x : groundSpace k Δ o s r h) b,
      R (puncturedDualGraphMap k Δ.dual o ⟨s, h⟩ ⟨r.1, r.2.1, r.2.2.2⟩ x) b →
        (kirillovComparison k Δ' o' s' r h').1 (T' x) = toClosed k C Δ'.dual o' s' b) :
    T = T' := by
  refine LinearEquiv.ext fun x => (bijective_kirillovComparison_fst k Δ' o' s' h' r).1 ?_
  obtain ⟨b, hb⟩ := ht.exists_rel k ⟨r.1, r.2.1, r.2.2.2⟩ Dg Δ.dual o ⟨s, h⟩
    (puncturedDualGraphMap k Δ.dual o ⟨s, h⟩ ⟨r.1, r.2.1, r.2.2.2⟩ x)
  rw [hT x b hb, hT' x b hb]

/-- **The identity.** For a sequence of moves from the dual decomposition to itself that relates
every string net to itself, as the empty sequence does, the isomorphism `T` of the ground space is
the identity. -/
theorem linearEquiv_groundSpace_eq_refl
    {R : space k C Δ.dual o s → space k C Δ.dual o s → Prop} (hR : ∀ a, R a a)
    {T : groundSpace k Δ o s r h ≃ₗ[k] groundSpace k Δ o s r h}
    (hT : ∀ (x : groundSpace k Δ o s r h) b,
      R (puncturedDualGraphMap k Δ.dual o ⟨s, h⟩ ⟨r.1, r.2.1, r.2.2.2⟩ x) b →
        (kirillovComparison k Δ o s r h).1 (T x) = toClosed k C Δ.dual o s b) :
    T = LinearEquiv.refl k _ :=
  eq_refl_of_kirillovComparison_fst_comp k Δ o s h r T fun x => hT x _ (hR _)

/-- **The composition law.** Let moves lead from the decomposition dual to `Δ` to the one dual to
`Δ'`, with the isomorphism `T` of the ground spaces, and on to the one dual to `Δ''`, with the
isomorphism `T'`. Then `T' ∘ T` is the isomorphism `T''` that belongs to the two sequences of
moves, one after the other. -/
theorem linearEquiv_groundSpace_trans
    {D'' V'' E'' F'' : Type t} [Finite D''] (Δ'' : CombinatorialMapB D'' V'' E'' F'')
    (o'' : Orientation Δ''.dual) (s'' : V'' → D'') (h'' : ∀ v, Δ''.dual.face (s'' v) = v)
    {f : labelSumSpace k C Δ.dual o s →ₗ[k] labelSumSpace k C Δ'.dual o' s'}
    {R : space k C Δ.dual o s → space k C Δ'.dual o' s' → Prop}
    (ht : IsTransition k ⟨r.1, r.2.1, r.2.2.2⟩ Dg Δ.dual o ⟨s, h⟩ Δ'.dual o' ⟨s', h'⟩ f R)
    {g : labelSumSpace k C Δ'.dual o' s' →ₗ[k] labelSumSpace k C Δ''.dual o'' s''}
    {S : space k C Δ'.dual o' s' → space k C Δ''.dual o'' s'' → Prop}
    (ht' : IsTransition k ⟨r.1, r.2.1, r.2.2.2⟩ Dg Δ'.dual o' ⟨s', h'⟩ Δ''.dual o'' ⟨s'', h''⟩
      g S)
    {T : groundSpace k Δ o s r h ≃ₗ[k] groundSpace k Δ' o' s' r h'}
    {T' : groundSpace k Δ' o' s' r h' ≃ₗ[k] groundSpace k Δ'' o'' s'' r h''}
    {T'' : groundSpace k Δ o s r h ≃ₗ[k] groundSpace k Δ'' o'' s'' r h''}
    (hT : ∀ (x : groundSpace k Δ o s r h) b,
      R (puncturedDualGraphMap k Δ.dual o ⟨s, h⟩ ⟨r.1, r.2.1, r.2.2.2⟩ x) b →
        (kirillovComparison k Δ' o' s' r h').1 (T x) = toClosed k C Δ'.dual o' s' b)
    (hT' : ∀ (y : groundSpace k Δ' o' s' r h') c,
      S (puncturedDualGraphMap k Δ'.dual o' ⟨s', h'⟩ ⟨r.1, r.2.1, r.2.2.2⟩ y) c →
        (kirillovComparison k Δ'' o'' s'' r h'').1 (T' y) = toClosed k C Δ''.dual o'' s'' c)
    (hT'' : ∀ (x : groundSpace k Δ o s r h) b c,
      R (puncturedDualGraphMap k Δ.dual o ⟨s, h⟩ ⟨r.1, r.2.1, r.2.2.2⟩ x) b → S b c →
        (kirillovComparison k Δ'' o'' s'' r h'').1 (T'' x) = toClosed k C Δ''.dual o'' s'' c) :
    T.trans T' = T'' := by
  refine LinearEquiv.ext fun x => (bijective_kirillovComparison_fst k Δ'' o'' s'' h'' r).1 ?_
  obtain ⟨b, hb⟩ := ht.exists_rel k ⟨r.1, r.2.1, r.2.2.2⟩ Dg Δ.dual o ⟨s, h⟩
    (puncturedDualGraphMap k Δ.dual o ⟨s, h⟩ ⟨r.1, r.2.1, r.2.2.2⟩ x)
  obtain ⟨c, hc⟩ := ht'.exists_rel k ⟨r.1, r.2.1, r.2.2.2⟩ Dg Δ'.dual o' ⟨s', h'⟩ b
  obtain ⟨c', hc'⟩ := ht'.exists_rel k ⟨r.1, r.2.1, r.2.2.2⟩ Dg Δ'.dual o' ⟨s', h'⟩
    (puncturedDualGraphMap k Δ'.dual o' ⟨s', h'⟩ ⟨r.1, r.2.1, r.2.2.2⟩ (T x))
  obtain ⟨Tc, hTc, -⟩ := ht'.exists_linearEquiv k ⟨r.1, r.2.1, r.2.2.2⟩ Dg Δ'.dual o' ⟨s', h'⟩
  refine (hT' (T x) c' hc').trans ((hTc _ c' hc').symm.trans (Eq.trans ?_
    ((hTc b c hc).trans (hT'' x b c hb hc).symm)))
  exact congrArg Tc ((kirillovComparison_fst_apply k Δ' o' s' h' r (T x)).symm.trans (hT x b hb))

end Transition

/-! ### Values -/

section Values

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : NormalisedDimRoots k C)

/-- There is a cell decomposition whose dual is the sphere with one vertex and a loop: the
sphere with one edge between two vertices. -/
theorem exists_dual_eq_loopSphere :
    ∃ Δ : CombinatorialMapB (Fin 2) (Fin 2) (Fin 1) (Fin 1), Δ.dual = loopSphere :=
  exists_dual_eq loopSphere

/-- There is a cell decomposition whose dual is the sphere with two vertices joined by two
edges. -/
theorem exists_dual_eq_bigonSphere :
    ∃ Δ : CombinatorialMapB (Fin 4) (Fin 2) (Fin 2) (Fin 2), Δ.dual = bigonSphere :=
  exists_dual_eq bigonSphere

/-- For the decomposition of the sphere with one edge between two vertices, whose dual has one
vertex and a loop, the Hamiltonian is zero: the plaquette operator of the one face is the
identity. -/
theorem levinWenHamiltonian_of_dual_eq_loopSphere
    {Δ : CombinatorialMapB (Fin 2) (Fin 2) (Fin 1) (Fin 1)} (hΔ : Δ.dual = loopSphere)
    (o : Orientation Δ.dual) (ho : o.1 0 = true)
    (hbase : ∀ v, Δ.dual.face ((id : Fin 2 → Fin 2) v) = v) :
    levinWenHamiltonian k (C := C) Δ o id r hbase = 0 := by
  have hS : ∑ᶠ p : Fin 1, (1 - plaquette k (C := C) Δ.dual o id p) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun p => by
      rw [plaquette_of_eq_loopSphere k hΔ o ho p, sub_self]
  unfold levinWenHamiltonian
  rw [hS, map_zero]

/-- For the decomposition of the sphere with one edge between two vertices the ground space is
the whole Hilbert space. -/
theorem groundSpace_eq_top_of_dual_eq_loopSphere
    {Δ : CombinatorialMapB (Fin 2) (Fin 2) (Fin 1) (Fin 1)} (hΔ : Δ.dual = loopSphere)
    (o : Orientation Δ.dual) (ho : o.1 0 = true)
    (hbase : ∀ v, Δ.dual.face ((id : Fin 2 → Fin 2) v) = v) :
    groundSpace k (C := C) Δ o id r hbase = ⊤ := by
  unfold groundSpace
  rw [levinWenHamiltonian_of_dual_eq_loopSphere k r hΔ o ho hbase, LinearMap.ker_zero]

/-- For the decomposition of the sphere with one edge between two vertices the ground space is
a line. -/
theorem finrank_groundSpace_of_dual_eq_loopSphere
    {Δ : CombinatorialMapB (Fin 2) (Fin 2) (Fin 1) (Fin 1)} (hΔ : Δ.dual = loopSphere)
    (o : Orientation Δ.dual) (ho : o.1 0 = true)
    (hbase : ∀ v, Δ.dual.face ((id : Fin 2 → Fin 2) v) = v) :
    Module.finrank k (groundSpace k (C := C) Δ o id r hbase) = 1 := by
  rw [groundSpace_eq_top_of_dual_eq_loopSphere k r hΔ o ho hbase, finrank_top]
  exact finrank_stateSpace_of_eq_loopSphere k hΔ o ho

/-- For the decomposition of the sphere with one edge between two vertices, whose dual has one
vertex and a loop, the comparison map `Φ_Δ` is defined on the whole Hilbert space, a line, and
maps it onto the string-net space of the sphere, a line (Kirillov, Corollary 3.8). -/
theorem kirillovComparison_fst_of_dual_eq_loopSphere
    {Δ : CombinatorialMapB (Fin 2) (Fin 2) (Fin 1) (Fin 1)} (hΔ : Δ.dual = loopSphere)
    (o : Orientation Δ.dual) (ho : o.1 0 = true)
    (hbase : ∀ v, Δ.dual.face ((id : Fin 2 → Fin 2) v) = v) :
    groundSpace k (C := C) Δ o id r hbase = ⊤ ∧
      Module.finrank k (groundSpace k (C := C) Δ o id r hbase) = 1 ∧
      LinearMap.range (kirillovComparison k (C := C) Δ o id r hbase).1 = ⊤ ∧
      Module.finrank k (closedSpace k C Δ.dual o id) = 1 := by
  have hΦ := bijective_kirillovComparison_fst k (C := C) Δ o id hbase r
  refine ⟨groundSpace_eq_top_of_dual_eq_loopSphere k r hΔ o ho hbase,
    finrank_groundSpace_of_dual_eq_loopSphere k r hΔ o ho hbase,
    LinearMap.range_eq_top.2 hΦ.2, ?_⟩
  rw [← (LinearEquiv.ofBijective _ hΦ).finrank_eq]
  exact finrank_groundSpace_of_dual_eq_loopSphere k r hΔ o ho hbase

omit r in
/-- Square roots of the dimensions as the source fixes them, with the root `1` for the unit
object and the same root for dual objects, exist for every spherical fusion category over an
algebraically closed field of characteristic zero; for them and the decomposition of the sphere
with one edge between two vertices the comparison map `Φ_Δ` maps the ground space, a line, onto
the string-net space of the sphere. -/
theorem exists_kirillovComparison_fst_of_dual_eq_loopSphere
    {Δ : CombinatorialMapB (Fin 2) (Fin 2) (Fin 1) (Fin 1)} (hΔ : Δ.dual = loopSphere)
    (o : Orientation Δ.dual) (ho : o.1 0 = true)
    (hbase : ∀ v, Δ.dual.face ((id : Fin 2 → Fin 2) v) = v) :
    ∃ r : NormalisedDimRoots k C,
      Module.finrank k (groundSpace k (C := C) Δ o id r hbase) = 1 ∧
        LinearMap.range (kirillovComparison k (C := C) Δ o id r hbase).1 = ⊤ :=
  let ⟨r, hr⟩ := exists_sq_smul_id_eq_dim_and_unit_and_dual k C
  ⟨⟨r, hr⟩, (kirillovComparison_fst_of_dual_eq_loopSphere k ⟨r, hr⟩ hΔ o ho hbase).2.1,
    (kirillovComparison_fst_of_dual_eq_loopSphere k ⟨r, hr⟩ hΔ o ho hbase).2.2.1⟩

/-- For the decomposition of the sphere whose dual has two vertices joined by two edges the
ground space is a line as well. -/
theorem finrank_groundSpace_of_dual_eq_bigonSphere
    {Δ : CombinatorialMapB (Fin 4) (Fin 2) (Fin 2) (Fin 2)} (hΔ : Δ.dual = bigonSphere)
    (o : Orientation Δ.dual) (ho0 : o.1 0 = true) (ho3 : o.1 3 = true)
    (hbase : ∀ v, Δ.dual.face ((![0, 1] : Fin 2 → Fin 4) v) = v) :
    Module.finrank k (groundSpace k (C := C) Δ o ![0, 1] r hbase) = 1 := by
  rw [groundSpace_eq_turaevViroSpace k Δ o ![0, 1] hbase r]
  exact finrank_range_cylinderStateSum_of_eq_bigonSphere k ⟨r.1, r.2.1⟩ hΔ o ho0 ho3

end Values

/-! ### Graded vector spaces -/

section VecG

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {G : Type v} [Group G] [Finite G]
  [Nontrivial G] (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- The ground space is a proper subspace of the Hilbert space in general: for the graded
vector spaces of a nontrivial finite group and the decomposition of the sphere whose dual has
two vertices joined by two edges, it is not the whole Hilbert space. -/
theorem groundSpace_ne_top_of_dual_eq_bigonSphere_vecG
    {Δ : CombinatorialMapB (Fin 4) (Fin 2) (Fin 2) (Fin 2)} (hΔ : Δ.dual = bigonSphere)
    (o : Orientation Δ.dual) (ho0 : o.1 0 = true) (ho3 : o.1 3 = true)
    (hbase : ∀ v, Δ.dual.face ((![0, 1] : Fin 2 → Fin 4) v) = v)
    (r : NormalisedDimRoots k (VecG k ω)) :
    groundSpace k (C := VecG k ω) Δ o ![0, 1] r hbase ≠ ⊤ := by
  rw [groundSpace_eq_turaevViroSpace k Δ o ![0, 1] hbase r]
  exact range_cylinderStateSum_ne_top_of_eq_bigonSphere_vecG ω hΔ o ho0 ho3 ⟨r.1, r.2.1⟩

/-- The Hamiltonian is not zero in general: for the graded vector spaces of a nontrivial finite
group and the decomposition of the sphere whose dual has two vertices joined by two edges. -/
theorem levinWenHamiltonian_ne_zero_of_dual_eq_bigonSphere_vecG
    {Δ : CombinatorialMapB (Fin 4) (Fin 2) (Fin 2) (Fin 2)} (hΔ : Δ.dual = bigonSphere)
    (o : Orientation Δ.dual) (ho0 : o.1 0 = true) (ho3 : o.1 3 = true)
    (hbase : ∀ v, Δ.dual.face ((![0, 1] : Fin 2 → Fin 4) v) = v)
    (r : NormalisedDimRoots k (VecG k ω)) :
    levinWenHamiltonian k (C := VecG k ω) Δ o ![0, 1] r hbase ≠ 0 := fun h =>
  groundSpace_ne_top_of_dual_eq_bigonSphere_vecG ω hΔ o ho0 ho3 hbase r
    (by unfold groundSpace; rw [h, LinearMap.ker_zero])

/-- The plaquette operators cut the ground space out of the Hilbert space: for the graded
vector spaces of a nontrivial finite group and the decomposition of the sphere whose dual has
two vertices joined by two edges, there is a state that is not a ground state; the class of its
string net is the image under `Φ_Δ` of a ground state, its projection. -/
theorem exists_forall_ne_and_kirillovComparison_fst_eq_of_dual_eq_bigonSphere_vecG
    {Δ : CombinatorialMapB (Fin 4) (Fin 2) (Fin 2) (Fin 2)} (hΔ : Δ.dual = bigonSphere)
    (o : Orientation Δ.dual) (ho0 : o.1 0 = true) (ho3 : o.1 3 = true)
    (hbase : ∀ v, Δ.dual.face ((![0, 1] : Fin 2 → Fin 4) v) = v)
    (r : NormalisedDimRoots k (VecG k ω)) :
    ∃ x : labelSumSpace k (VecG k ω) Δ.dual o ![0, 1],
      (∀ y : groundSpace k (C := VecG k ω) Δ o ![0, 1] r hbase,
        (y : labelSumSpace k (VecG k ω) Δ.dual o ![0, 1]) ≠ x) ∧
      ∃ y : groundSpace k (C := VecG k ω) Δ o ![0, 1] r hbase,
        (kirillovComparison k Δ o ![0, 1] r hbase).1 y =
          toClosed k (VecG k ω) Δ.dual o ![0, 1]
            (puncturedDualGraphMap k Δ.dual o ⟨![0, 1], hbase⟩ ⟨r.1, r.2.1, r.2.2.2⟩ x) := by
  have hne := groundSpace_ne_top_of_dual_eq_bigonSphere_vecG ω hΔ o ho0 ho3 hbase r
  obtain ⟨x, hx⟩ : ∃ x : labelSumSpace k (VecG k ω) Δ.dual o ![0, 1],
      x ∉ groundSpace k (C := VecG k ω) Δ o ![0, 1] r hbase := by
    by_contra hall
    exact hne (Submodule.eq_top_iff'.2 fun x => not_not.1 fun hx => hall ⟨x, hx⟩)
  obtain ⟨y, -, hy⟩ := kirillovComparison_fst_cylinderStateSum k Δ o ![0, 1] hbase r x
  exact ⟨x, fun y hy => hx (hy ▸ y.2), y, hy⟩

end VecG

end KirillovComparisonSanity

end StringNet
