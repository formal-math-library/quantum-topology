import Canon.Skein.Planar.AssociationScheme
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Notation

open Set Matrix MulAction PlanarAlgebra

noncomputable section

/-- Degenerate case: the empty family of `2 × 2` matrices is an association scheme, with Bose–Mesner
algebra `0` (the span of nothing, not the unital algebra it would generate). -/
theorem isAssociationScheme_empty :
    IsAssociationScheme (Fin.elim0 : Fin 0 → Matrix (Fin 2) (Fin 2) ℚ) ∧
      boseMesnerAlgebra (Fin.elim0 : Fin 0 → Matrix (Fin 2) (Fin 2) ℚ) = ⊥ := by
  have h : boseMesnerAlgebra (Fin.elim0 : Fin 0 → Matrix (Fin 2) (Fin 2) ℚ) = ⊥ := by
    rw [boseMesnerAlgebra, Set.range_eq_empty, Submodule.span_empty]
  refine ⟨⟨fun i => i.elim0, ?_, ?_⟩, h⟩
  · intro B hB C _
    rw [h, Submodule.mem_bot] at hB ⊢
    rw [hB, Matrix.zero_mul]
  · intro B hB C _
    rw [h, Submodule.mem_bot] at hB ⊢
    rw [hB, Matrix.zero_hadamard]

/-- Non-instance: the single matrix `2 · I₁` spans a space closed under both products, but it is
not a `(0,1)` matrix, so it is not an association scheme. -/
theorem not_isAssociationScheme_two_smul_one :
    ¬IsAssociationScheme ![(2 : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ)] := by
  intro h
  have := h.zero_or_one 0 0 0
  norm_num at this

/-- Non-instance: `{I, F}` with `F = [[1,1],[1,0]]` spans an algebra (`F² = I + F`) that is not
closed under the Hadamard product: `I ⊙ F = E₀₀` is not a combination of `I` and `F`. -/
theorem not_isAssociationScheme_fibonacci :
    ¬IsAssociationScheme ![(1 : Matrix (Fin 2) (Fin 2) ℚ), !![1, 1; 1, 0]] := by
  intro h
  have hI : (1 : Matrix (Fin 2) (Fin 2) ℚ) ∈
      boseMesnerAlgebra ![(1 : Matrix (Fin 2) (Fin 2) ℚ), !![1, 1; 1, 0]] :=
    Submodule.subset_span ⟨0, rfl⟩
  have hF : !![(1 : ℚ), 1; 1, 0] ∈
      boseMesnerAlgebra ![(1 : Matrix (Fin 2) (Fin 2) ℚ), !![1, 1; 1, 0]] :=
    Submodule.subset_span ⟨1, rfl⟩
  have hmem := h.hadamard_mem _ hI _ hF
  rw [boseMesnerAlgebra, Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  have h00 := congrFun (congrFun hc 0) 0
  have h01 := congrFun (congrFun hc 0) 1
  have h11 := congrFun (congrFun hc 1) 1
  simp [Fin.sum_univ_two, hadamard] at h00 h01 h11
  linarith

/-- Non-instance: `{E₀₁, E₁₀}` is closed under the Hadamard product (`E₀₁ ⊙ E₁₀ = 0`) but not
under the matrix product: `E₀₁ E₁₀ = E₀₀` is not a combination of `E₀₁` and `E₁₀`. -/
theorem not_isAssociationScheme_offDiagonalUnits :
    ¬IsAssociationScheme ![!![(0 : ℚ), 1; 0, 0], !![(0 : ℚ), 0; 1, 0]] := by
  intro h
  have h1 : !![(0 : ℚ), 1; 0, 0] ∈
      boseMesnerAlgebra ![!![(0 : ℚ), 1; 0, 0], !![(0 : ℚ), 0; 1, 0]] :=
    Submodule.subset_span ⟨0, rfl⟩
  have h2 : !![(0 : ℚ), 0; 1, 0] ∈
      boseMesnerAlgebra ![!![(0 : ℚ), 1; 0, 0], !![(0 : ℚ), 0; 1, 0]] :=
    Submodule.subset_span ⟨1, rfl⟩
  have hmem := h.mul_mem _ h1 _ h2
  rw [boseMesnerAlgebra, Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  have h00 := congrFun (congrFun hc 0) 0
  simp [Fin.sum_univ_two, Matrix.mul_apply] at h00

/-- Test (trivial group): the orbits of `⊥` on `S × S` are single pairs, and the orbital matrix of
`(a, b)` is the matrix unit `E_{ab}` (entry `1` in row `a`, column `b`). -/
theorem orbitalMatrix_bot {S : Type*} [DecidableEq S] (a b : S) :
    orbitalMatrix ℚ (Quotient.mk _ (a, b) :
      orbitRel.Quotient (⊥ : Subgroup (Equiv.Perm S)) (S × S)) = Matrix.single a b 1 := by
  ext x y
  simp only [orbitalMatrix, Matrix.of_apply, Matrix.single, Quotient.eq, orbitRel_apply,
    mem_orbit_iff]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨g, hg⟩
    rw [Subsingleton.elim g 1, one_smul] at hg
    exact Prod.ext_iff.mp hg
  · rintro ⟨rfl, rfl⟩
    exact ⟨1, one_smul _ _⟩

/-- Characterisation (transitive action): the orbit of the diagonal pair `(x, x)` is the diagonal,
so its orbital matrix is the identity `A₀ = I` of the scheme. -/
theorem orbitalMatrix_mk_self {G S : Type*} [Group G] [MulAction G S] [IsPretransitive G S]
    [DecidableEq S] (x : S) :
    orbitalMatrix ℚ (Quotient.mk _ (x, x) : orbitRel.Quotient G (S × S)) = 1 := by
  ext a b
  have key : (Quotient.mk _ (a, b) : orbitRel.Quotient G (S × S)) = Quotient.mk _ (x, x) ↔
      a = b := by
    constructor
    · intro h
      obtain ⟨g, hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact h))
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hg
      exact h1.symm.trans h2
    · rintro rfl
      obtain ⟨g, hg⟩ := exists_smul_eq G x a
      exact Quotient.sound (orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨g, Prod.ext hg hg⟩))
  simp only [orbitalMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases hab : a = b
  · rw [if_pos (key.mpr hab), if_pos hab]
  · rw [if_neg (mt key.mp hab), if_neg hab]

/-- Characterisation: every orbital `2`-box lies in both planar subalgebras of `P^σ` — it is fixed
by the diagonal action of `G` on spins, and it is among the generators of the other. -/
theorem orbitalSpinBox_mem {G S : Type*} [Group G] [MulAction G S] {Q : ℕ} (e : S ≃ Fin Q)
    (O : orbitRel.Quotient G (S × S)) :
    orbitalSpinBox ℚ e O ∈ spinFixedPoints ℚ G e 2 ∧
      orbitalSpinBox ℚ e O ∈ orbitalPlanarSubalgebra ℚ G e 2 := by
  refine ⟨?_, ?_⟩
  · rw [spinFixedPoints, Submodule.mem_iInf]
    intro g
    rw [LinearMap.mem_eqLocus]
    funext i
    simp only [LinearMap.funLeft_apply, LinearMap.id_apply, orbitalSpinBox, orbitalMatrix,
      Matrix.of_apply, Equiv.symm_apply_apply]
    have hq : (Quotient.mk _ (g • e.symm (i 0), g • e.symm (i 1)) :
        orbitRel.Quotient G (S × S)) = Quotient.mk _ (e.symm (i 0), e.symm (i 1)) :=
      Quotient.sound (mem_orbit (e.symm (i 0), e.symm (i 1)) g)
    by_cases h : (Quotient.mk _ (e.symm (i 0), e.symm (i 1)) : orbitRel.Quotient G (S × S)) = O
    · rw [if_pos (hq.trans h), if_pos h]
    · rw [if_neg fun h' => h (hq.symm.trans h'), if_neg h]
  · simp only [orbitalPlanarSubalgebra, spinGenerated, Submodule.mem_iInf]
    intro C hS _
    exact hS ⟨2, orbitalSpinBox ℚ e O⟩ ⟨O, rfl⟩

/-- Test (trivial group): the orbital `2`-box of `(a, b)` under `⊥` is the indicator of the spin
pair `(e a, e b)`, row spin `i 0` on top — the matrix unit `E_{e a, e b}` read as a `2`-box. -/
theorem orbitalSpinBox_bot {S : Type*} {Q : ℕ} (e : S ≃ Fin Q) (a b : S) (i : Fin 2 → Fin Q) :
    orbitalSpinBox ℚ e (Quotient.mk _ (a, b) :
      orbitRel.Quotient (⊥ : Subgroup (Equiv.Perm S)) (S × S)) i =
      if i 0 = e a ∧ i 1 = e b then 1 else 0 := by
  classical
  rw [orbitalSpinBox, orbitalMatrix_bot, Matrix.single_apply]
  exact if_congr (and_congr (e.eq_symm_apply.trans eq_comm) (e.eq_symm_apply.trans eq_comm)) rfl rfl

/-- Non-instance: for `S₂` on two spins, the matrix unit `E₀₀` (the `2`-box supported at `(0, 0)`)
is not fixed: the transposition carries it to `E₁₁`. -/
theorem not_mem_spinFixedPoints_single :
    (fun i : Fin 2 → Fin 2 => if i 0 = 0 ∧ i 1 = 0 then (1 : ℚ) else 0) ∉
      spinFixedPoints ℚ (Equiv.Perm (Fin 2)) (Equiv.refl (Fin 2)) 2 := by
  intro h
  rw [spinFixedPoints, Submodule.mem_iInf] at h
  have := congrFun (LinearMap.mem_eqLocus.mp (h (Equiv.swap 0 1))) ![1, 1]
  simp [Equiv.Perm.smul_def, Equiv.swap_apply_right] at this

/-- `Φ₀` preserves the `G`-fixed points: if every label of `T` is fixed by the diagonal action on
spins, so is `pottsValue T` (reindex the black-region spins and the disc spins by `g`). -/
theorem pottsValue_mem_spinFixedPoints {K : Type*} [Field K] {G S : Type*} [Group G]
    [MulAction G S] {Q : ℕ} (e : S ≃ Fin Q)
    (T : LabelledPlanarTangle fun j => (Fin j → Fin Q) → K)
    (hT : ∀ i, T.label i ∈ spinFixedPoints K G e _) :
    pottsValue T ∈ spinFixedPoints K G e _ := by
  rw [spinFixedPoints, Submodule.mem_iInf]
  intro h
  rw [LinearMap.mem_eqLocus]
  funext f
  simp only [LinearMap.funLeft_apply, LinearMap.id_apply]
  let π : Fin Q ≃ Fin Q := (e.symm.trans (MulAction.toPerm h)).trans e
  have hL : ∀ i (g : Fin (T.diagram.colour i.succ) → Fin Q),
      T.label i (π ∘ g) = T.label i g := by
    intro i g
    have := hT i
    rw [spinFixedPoints, Submodule.mem_iInf] at this
    exact congrFun (LinearMap.mem_eqLocus.mp (this h)) g
  unfold pottsValue
  rw [← finsum_comp_equiv (Equiv.arrowCongr (Equiv.refl _) π)]
  refine finsum_congr fun σ => ?_
  refine (Fintype.sum_equiv (Equiv.piCongrRight fun i => Equiv.arrowCongr (Equiv.refl _) π) _ _
    fun g => ?_).symm
  simp only [Equiv.piCongrRight_apply, Equiv.arrowCongr_apply]
  congr 1
  · exact propext <| forall_congr' fun C => forall₂_congr fun p _ =>
      and_congr (forall₂_congr fun j _ => π.apply_eq_iff_eq.symm)
        (forall₃_congr fun i j _ => π.apply_eq_iff_eq.symm)
  · exact (Finset.prod_congr rfl fun i _ => hL i (g i)).symm

/-- Characterisation (Jones, *Planar algebras I*, p. 49): the planar subalgebra generated by the
orbital `2`-boxes lies in the `G`-fixed points, which contain the boxes and are closed under
`Φ₀`. -/
theorem orbitalPlanarSubalgebra_le_spinFixedPoints {K : Type*} [Field K] {G S : Type*} [Group G]
    [MulAction G S] {Q : ℕ} (e : S ≃ Fin Q) (k : ℕ) :
    orbitalPlanarSubalgebra K G e k ≤ spinFixedPoints K G e k := by
  intro y hy
  simp only [orbitalPlanarSubalgebra, spinGenerated, Submodule.mem_iInf] at hy
  refine hy (fun j => spinFixedPoints K G e j) ?_
    fun T _ hL => pottsValue_mem_spinFixedPoints e T hL
  rintro _ ⟨O, rfl⟩
  rw [spinFixedPoints, Submodule.mem_iInf]
  intro g
  rw [LinearMap.mem_eqLocus]
  funext i
  simp only [LinearMap.funLeft_apply, LinearMap.id_apply, orbitalSpinBox, orbitalMatrix,
    Matrix.of_apply, Equiv.symm_apply_apply]
  have hq : (Quotient.mk _ (g • e.symm (i 0), g • e.symm (i 1)) :
      orbitRel.Quotient G (S × S)) = Quotient.mk _ (e.symm (i 0), e.symm (i 1)) :=
    Quotient.sound (mem_orbit (e.symm (i 0), e.symm (i 1)) g)
  rw [hq]

/-- Non-instance: for `S₂` on two spins, the `2`-box `E₀₀` is not in the planar subalgebra
generated by the orbital `2`-boxes (it is not even `S₂`-fixed). -/
theorem not_mem_orbitalPlanarSubalgebra_single :
    (fun i : Fin 2 → Fin 2 => if i 0 = 0 ∧ i 1 = 0 then (1 : ℚ) else 0) ∉
      orbitalPlanarSubalgebra ℚ (Equiv.Perm (Fin 2)) (Equiv.refl (Fin 2)) 2 :=
  fun h => not_mem_spinFixedPoints_single (orbitalPlanarSubalgebra_le_spinFixedPoints _ 2 h)

/-- Characterisation: `spinGenerated` is the least family of subspaces of `P^σ` containing the
generators and closed under every `Φ₀` contraction. -/
theorem spinGenerated_isLeast (Q : ℕ) (S : Set (Σ j, (Fin j → Fin Q) → ℚ)) :
    (∀ x ∈ S, x.2 ∈ spinGenerated ℚ Q S x.1) ∧
      (∀ T : LabelledPlanarTangle fun j => (Fin j → Fin Q) → ℚ,
        (T.diagram.colour 0 = 0 → ¬T.IsOuterBlack) →
        (∀ i, T.label i ∈ spinGenerated ℚ Q S _) → pottsValue T ∈ spinGenerated ℚ Q S _) ∧
      ∀ C : ∀ j, Submodule ℚ ((Fin j → Fin Q) → ℚ), (∀ x ∈ S, x.2 ∈ C x.1) →
        (∀ T : LabelledPlanarTangle fun j => (Fin j → Fin Q) → ℚ,
          (T.diagram.colour 0 = 0 → ¬T.IsOuterBlack) → (∀ i, T.label i ∈ C _) →
          pottsValue T ∈ C _) → ∀ k, spinGenerated ℚ Q S k ≤ C k := by
  refine ⟨fun x hx => ?_, fun T hT hL => ?_, fun C hS hC k y hy => ?_⟩
  · simp only [spinGenerated, Submodule.mem_iInf]
    intro C hS _
    exact hS x hx
  · simp only [spinGenerated, Submodule.mem_iInf] at hL ⊢
    intro C hS hC
    exact hC T hT fun i => hL i C hS hC
  · simp only [spinGenerated, Submodule.mem_iInf] at hy
    exact hy C hS hC

/-- The `G`-invariant matrices on `S`: `M (g • x) (g • y) = M x y` for all `g`, `x`, `y` (the fixed
points of conjugation by the permutation matrices of `G`). -/
def orbitalInvariant (K : Type*) [Field K] (G : Type*) [Group G] (S : Type*) [MulAction G S] :
    Submodule K (Matrix S S K) where
  carrier := {M | ∀ (g : G) x y, M (g • x) (g • y) = M x y}
  add_mem' hM hN g x y := by simp [hM g x y, hN g x y]
  zero_mem' _ _ _ := rfl
  smul_mem' c M hM g x y := by simp [hM g x y]

/-- Characterisation: on a finite set, the Bose–Mesner algebra of the orbital matrices is the
algebra of `G`-invariant matrices. -/
theorem boseMesnerAlgebra_orbitalMatrix {K : Type*} [Field K] {G : Type*} [Group G] {S : Type*}
    [Fintype S] [MulAction G S] :
    boseMesnerAlgebra (orbitalMatrix K : orbitRel.Quotient G (S × S) → Matrix S S K) =
      orbitalInvariant K G S := by
  classical
  apply le_antisymm
  · rw [boseMesnerAlgebra, Submodule.span_le]
    rintro _ ⟨O, rfl⟩ g x y
    have hq : (Quotient.mk _ (g • x, g • y) : orbitRel.Quotient G (S × S)) =
        Quotient.mk _ (x, y) := Quotient.sound (mem_orbit (x, y) g)
    simp only [orbitalMatrix, Matrix.of_apply]
    rw [hq]
  · intro M hM
    have := Fintype.ofFinite (orbitRel.Quotient G (S × S))
    have hsum : M = ∑ O : orbitRel.Quotient G (S × S), M O.out.1 O.out.2 • orbitalMatrix K O := by
      ext x y
      rw [Matrix.sum_apply]
      simp only [Matrix.smul_apply, orbitalMatrix, Matrix.of_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      obtain ⟨g, hg⟩ := mem_orbit_iff.mp
        (orbitRel_apply.mp (Quotient.mk_out (s := orbitRel G (S × S)) (x, y)))
      rw [← hg]
      exact (hM g x y).symm
    rw [hsum]
    exact Submodule.sum_mem _ fun O _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨O, rfl⟩)

/-- Characterisation: the orbital matrices of any action of a group on a finite set form an
association scheme (Jones, *Planar algebras I*, p. 49): their span, the `G`-invariant matrices, is
closed under the matrix product (reindex the sum by `g`) and the Hadamard product. -/
theorem isAssociationScheme_orbitalMatrix (K : Type*) [Field K] (G : Type*) [Group G] (S : Type*)
    [Fintype S] [MulAction G S] :
    IsAssociationScheme (orbitalMatrix K : orbitRel.Quotient G (S × S) → Matrix S S K) := by
  classical
  refine ⟨fun O x y => ?_, ?_, ?_⟩
  · simp only [orbitalMatrix, Matrix.of_apply]
    split_ifs <;> simp
  · rw [boseMesnerAlgebra_orbitalMatrix]
    intro B hB C hC g x y
    simp only [Matrix.mul_apply]
    exact (Fintype.sum_equiv (MulAction.toPerm g) (fun z => B x z * C z y) _ fun z => by
      rw [MulAction.toPerm_apply, hB g x z, hC g z y]).symm
  · rw [boseMesnerAlgebra_orbitalMatrix]
    intro B hB C hC g x y
    simp only [Matrix.hadamard_apply, hB g x y, hC g x y]

/-- The dihedral group `D₅` of the regular pentagon, as the group of permutations of the vertices
`ZMod 5` generated by the rotation `i ↦ i + 1` and the reflection `i ↦ -i`. -/
def pentagonDihedral : Subgroup (Equiv.Perm (ZMod 5)) :=
  Subgroup.closure {Equiv.addRight 1, Equiv.neg (ZMod 5)}

/-- Example (Jones, *Planar algebras I*, p. 49, the dihedral group on five points): the
association scheme of `D₅` acting on the five vertices of the pentagon — its orbital matrices
over `ℚ` (the identity, the edge and the diagonal adjacency matrices of the pentagon). -/
theorem isAssociationScheme_pentagon :
    IsAssociationScheme (orbitalMatrix ℚ :
      orbitRel.Quotient pentagonDihedral (ZMod 5 × ZMod 5) → Matrix (ZMod 5) (ZMod 5) ℚ) :=
  isAssociationScheme_orbitalMatrix ℚ pentagonDihedral (ZMod 5)
