import Canon.Ptolemy.Decoration
import Canon.Lemmas.Ptolemy.CubeDecoration
import Canon.Lemmas.Ptolemy.DecorationUnipotent
import Canon.Models.TruncatedDoubleAllCorners

/-!
# Tests for decorated representations and their coordinates

The determinants do not depend on the representatives and are unchanged by simultaneous
conjugation. The trivial representation of the doubled truncated tetrahedron, decorated by four
lines in general position, is generic, with coordinates a point of the Ptolemy variety; decorated
by one coset it is not generic. On eight tetrahedra glued as a cube a generic decoration has a
representation that is not trivial and moves cosets, and over a triangulation of a manifold every
decorated representation is boundary-unipotent.
-/

noncomputable section

namespace Ptolemy.Sanity

open Matrix Set
open scoped Manifold


variable {n : ℕ} {t : Fin 4 → ℕ}

/-- The centre of the standard tetrahedron is its barycentre. -/
theorem simplexCentre_eq_barycenter : TetrahedralGluing.simplexCentre = stdSimplex.barycenter :=
  Subtype.ext (funext fun i => by simp [TetrahedralGluing.simplexCentre])

/-- The block of a column of `columnsMatrix`. -/
def block (ht : ∑ i, t i = n) (k : Fin n) : Fin 4 :=
  (finSigmaFinEquiv.symm (Fin.cast ht.symm k)).1

/-- The place of a column within its block. -/
def place (ht : ∑ i, t i = n) (k : Fin n) : Fin n :=
  Fin.castLE ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans
    ht.le) (finSigmaFinEquiv.symm (Fin.cast ht.symm k)).2

theorem eq_sum_add (ht : ∑ i, t i = n) (k : Fin n) :
    (k : ℕ) = (∑ i : Fin (block ht k : ℕ), t (Fin.castLE (block ht k).2.le i)) + place ht k := by
  conv_lhs => rw [show (k : ℕ) = (Fin.cast ht.symm k : ℕ) from rfl,
    ← finSigmaFinEquiv.apply_symm_apply (Fin.cast ht.symm k), finSigmaFinEquiv_apply]
  rfl

theorem exists_column (ht : ∑ i, t i = n) (i : Fin 4) {j : ℕ} (hj : j < t i) :
    ∃ k, block ht k = i ∧ (place ht k : ℕ) = j := by
  refine ⟨Fin.cast ht (finSigmaFinEquiv ⟨i, ⟨j, hj⟩⟩), ?_⟩
  have e : finSigmaFinEquiv.symm (Fin.cast ht.symm (Fin.cast ht (finSigmaFinEquiv ⟨i, ⟨j, hj⟩⟩))) =
      (⟨i, ⟨j, hj⟩⟩ : (i : Fin 4) × Fin (t i)) := by
    simp
  exact ⟨congrArg Sigma.fst e, congrArg (fun s : (i : Fin 4) × Fin (t i) => (s.2 : ℕ)) e⟩

theorem eq_of_block_place (ht : ∑ i, t i = n) {k k' : Fin n} (hb : block ht k = block ht k')
    (hp : place ht k = place ht k') : k = k' := by
  apply Fin.ext
  rw [eq_sum_add ht k, eq_sum_add ht k', hb, hp]

/-- Multiplying the representatives by upper unitriangular matrices does not change the
determinant. -/
theorem det_columnsMatrix_mul (A U : Fin 4 → Matrix (Fin n) (Fin n) ℂ)
    (hU : ∀ i, (∀ a b, b < a → U i a b = 0) ∧ ∀ a, U i a a = 1) (ht : ∑ i, t i = n) :
    (columnsMatrix (fun i => A i * U i) t ht).det = (columnsMatrix A t ht).det := by
  classical
  let V : Matrix (Fin n) (Fin n) ℂ := of fun k' k =>
    if block ht k' = block ht k then U (block ht k) (place ht k') (place ht k) else 0
  have hV : columnsMatrix (fun i => A i * U i) t ht = columnsMatrix A t ht * V := by
    ext r k
    change ∑ j, A (block ht k) r j * U (block ht k) j (place ht k) =
      ∑ k', A (block ht k') r (place ht k') *
        (if block ht k' = block ht k then U (block ht k) (place ht k') (place ht k) else 0)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k' => block ht k' = block ht k)
      (fun k' => A (block ht k') r (place ht k') *
        (if block ht k' = block ht k then U (block ht k) (place ht k') (place ht k) else 0)),
      Finset.sum_eq_zero (s := Finset.univ.filter fun k' => ¬block ht k' = block ht k)
        (fun k' hk' => by rw [if_neg (Finset.mem_filter.1 hk').2, mul_zero]), add_zero]
    symm
    rw [Finset.sum_congr rfl (fun k' hk' => by
      rw [if_pos (Finset.mem_filter.1 hk').2, (Finset.mem_filter.1 hk').2]),
      ← Finset.sum_image (g := place ht)
        (f := fun j => A (block ht k) r j * U (block ht k) j (place ht k))
        (fun a ha b hb => eq_of_block_place ht ((Finset.mem_filter.1 ha).2.trans
          (Finset.mem_filter.1 hb).2.symm))]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    have hlt : (place ht k : ℕ) < t (block ht k) :=
      (finSigmaFinEquiv.symm (Fin.cast ht.symm k)).2.2
    rw [(hU _).1 j (place ht k), mul_zero]
    by_contra h
    obtain ⟨k', hb, hp⟩ := exists_column ht (block ht k)
      (j := j) (lt_of_le_of_lt (not_lt.1 h) hlt)
    exact hj (Finset.mem_image.2 ⟨k', Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩, Fin.ext hp⟩)
  have hV' : V.IsUpperTriangular := ?_
  rw [hV, det_mul, det_of_isUpperTriangular hV', Finset.prod_eq_one, mul_one]
  · intro k _
    simpa [V] using (hU (block ht k)).2 (place ht k)
  · intro k' k hkk
    change (if block ht k' = block ht k then _ else (0 : ℂ)) = 0
    split_ifs with hb
    · refine (hU _).1 _ _ (Fin.lt_def.2 ?_)
      have h1 := eq_sum_add ht k
      have h2 := eq_sum_add ht k'
      have : (k : ℕ) < k' := hkk
      rw [hb] at h2
      omega
    · rfl


/-- The columns in the order of the blocks: one of `A₀`, none of `A₁`, two of `A₂`. -/
theorem columnsMatrix_example (A : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ) :
    columnsMatrix A ![1, 0, 2, 0] rfl =
      !![A 0 0 0, A 2 0 0, A 2 0 1; A 0 1 0, A 2 1 0, A 2 1 1; A 0 2 0, A 2 2 0, A 2 2 1] := by
  ext r k
  fin_cases r <;> fin_cases k <;> rfl

/-- All the matrices of size two. -/
theorem columnsMatrix_two (A : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    columnsMatrix A ![2, 0, 0, 0] rfl = A 0 ∧
    columnsMatrix A ![0, 2, 0, 0] rfl = A 1 ∧
    columnsMatrix A ![0, 0, 2, 0] rfl = A 2 ∧
    columnsMatrix A ![0, 0, 0, 2] rfl = A 3 ∧
    columnsMatrix A ![1, 1, 0, 0] rfl = !![A 0 0 0, A 1 0 0; A 0 1 0, A 1 1 0] ∧
    columnsMatrix A ![1, 0, 1, 0] rfl = !![A 0 0 0, A 2 0 0; A 0 1 0, A 2 1 0] ∧
    columnsMatrix A ![1, 0, 0, 1] rfl = !![A 0 0 0, A 3 0 0; A 0 1 0, A 3 1 0] ∧
    columnsMatrix A ![0, 1, 1, 0] rfl = !![A 1 0 0, A 2 0 0; A 1 1 0, A 2 1 0] ∧
    columnsMatrix A ![0, 1, 0, 1] rfl = !![A 1 0 0, A 3 0 0; A 1 1 0, A 3 1 0] ∧
    columnsMatrix A ![0, 0, 1, 1] rfl = !![A 2 0 0, A 3 0 0; A 2 1 0, A 3 1 0] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext r k <;> fin_cases r <;>
    fin_cases k <;> rfl

/-- A common left factor comes out. -/
theorem columnsMatrix_left_mul (B : Matrix (Fin n) (Fin n) ℂ)
    (A : Fin 4 → Matrix (Fin n) (Fin n) ℂ) (ht : ∑ i, t i = n) :
    columnsMatrix (fun i => B * A i) t ht = B * columnsMatrix A t ht := by
  ext r k
  rfl

/-- Representatives of the same cosets give the same determinants. -/
theorem det_columnsMatrix_of_eq {A B : Fin 4 → SpecialLinearGroup (Fin n) ℂ}
    (h : ∀ i, (A i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = B i)
    (ht : ∑ i, t i = n) :
    (columnsMatrix (fun i => (A i : Matrix (Fin n) (Fin n) ℂ)) t ht).det =
      (columnsMatrix (fun i => (B i : Matrix (Fin n) (Fin n) ℂ)) t ht).det := by
  have hu : ∀ i, ∃ u ∈ unipotentSubgroup n, B i = A i * u := fun i =>
    ⟨(A i)⁻¹ * B i, QuotientGroup.eq.1 (h i), (mul_inv_cancel_left _ _).symm⟩
  choose u hu hB using hu
  simp only [hB]
  refine (det_columnsMatrix_mul _ _ (fun i => ?_) ht).symm
  obtain ⟨b, hb, hbu⟩ := hu i
  rw [← hbu]
  exact ⟨fun a c hac => b.2 hac, fun a => congrFun hb a⟩

variable {Y : Type*} [TopologicalSpace Y] {τ : Type*}
  {g : TetrahedralGluing τ} {ι : C(↥(g.idealVerticesᶜ), Y)} {y₀ : Y}

/-- Equivalent decorations have the same coordinates. -/
theorem hasCoordinates_of_equivalent {d d' : DecoratedRepresentation g ι y₀ n}
    (e : d.Equivalent d') {c : τ → Index n → ℂ} (hc : d.HasCoordinates c) :
    d'.HasCoordinates c := by
  obtain ⟨a, -, ha⟩ := e
  intro s ξ A hA p
  have := hc s ξ (fun i => a⁻¹ * A i) (fun i => by
    show a⁻¹ • (A i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = _
    rw [hA, ha, inv_smul_smul]) p
  exact this.trans <| (congrArg Matrix.det (columnsMatrix_left_mul (↑a⁻¹ : Matrix (Fin n) (Fin n) ℂ)
    (fun i => (A i : Matrix (Fin n) (Fin n) ℂ)) p.2.1)).trans <|
    (det_mul _ _).trans ((congrArg (· * _) (a⁻¹).2).trans (one_mul _))

/-- Lifts that differ by a loop give the same values: the determinants only see the tetrahedron. -/
theorem det_columnsMatrix_lift (d : DecoratedRepresentation g ι y₀ n)
    (p : FundamentalGroup Y y₀) (s : τ)
    (ξ : Path.Homotopic.Quotient y₀ (ι (g.centre s)))
    {A B : Fin 4 → SpecialLinearGroup (Fin n) ℂ}
    (hA : ∀ i, (A i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = d.coset s ξ i)
    (hB : ∀ i, (B i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) =
      d.coset s ((FundamentalGroup.toPath p⁻¹).trans ξ) i)
    (ht : ∑ i, t i = n) :
    (columnsMatrix (fun i => (A i : Matrix (Fin n) (Fin n) ℂ)) t ht).det =
      (columnsMatrix (fun i => (B i : Matrix (Fin n) (Fin n) ℂ)) t ht).det := by
  rw [det_columnsMatrix_of_eq (A := B) (B := fun i => d.rep p * A i) (fun i => by
    rw [hB i, d.coset_equivariant, ← hA i]; rfl) ht]
  exact .symm <| (congrArg Matrix.det (columnsMatrix_left_mul (↑(d.rep p) : Matrix (Fin n) (Fin n) ℂ)
    (fun i => (A i : Matrix (Fin n) (Fin n) ℂ)) ht)).trans <|
    (det_mul _ _).trans ((congrArg (· * _) (d.rep p).2).trans (one_mul _))

/-- The loops act on the left: first `q`, then `p`. -/
theorem coset_mul (d : DecoratedRepresentation g ι y₀ n) (p q : FundamentalGroup Y y₀)
    (s : τ) (ξ : Path.Homotopic.Quotient y₀ (ι (g.centre s))) (i : Fin 4) :
    d.coset s ((FundamentalGroup.toPath (p * q)⁻¹).trans ξ) i =
      d.rep p • d.coset s ((FundamentalGroup.toPath q⁻¹).trans ξ) i := by
  rw [d.coset_equivariant, d.coset_equivariant, map_mul, mul_smul]

/-- A loop fixing a vertex with coset `A N` is sent into `A N A⁻¹`. -/
theorem rep_mem_of_fixed (d : DecoratedRepresentation g ι y₀ n)
    (p : FundamentalGroup Y y₀) (s : τ)
    (ξ : Path.Homotopic.Quotient y₀ (ι (g.centre s))) (i : Fin 4)
    (hp : d.coset s ((FundamentalGroup.toPath p⁻¹).trans ξ) i = d.coset s ξ i)
    (A : SpecialLinearGroup (Fin n) ℂ)
    (hA : (A : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = d.coset s ξ i) :
    A⁻¹ * d.rep p * A ∈ unipotentSubgroup n := by
  rw [d.coset_equivariant, ← hA] at hp
  have := QuotientGroup.eq.1 hp.symm
  simpa [mul_assoc] using this

/-- The common vertex of two neighbouring lifts carries one coset, whatever its two labels. -/
theorem coset_common_vertex (d : DecoratedRepresentation g ι y₀ n) (f : τ × Fin 4)
    (ξ : Path.Homotopic.Quotient y₀ (ι (g.centre f.1))) (i j : Fin 4)
    (hi : i ≠ f.2) (hj : g.vertexMap f i = j) :
    d.coset (g.partner f).1
      (ξ.trans ⟦(g.crossing f).map ι.continuous⟧) j = d.coset f.1 ξ i := by
  rw [← hj, d.coset_crossing f ξ i hi]

/-- The coordinates are unique wherever a lift exists. -/
theorem hasCoordinates_unique (d : DecoratedRepresentation g ι y₀ n) {c c' : τ → Index n → ℂ}
    (hc : d.HasCoordinates c) (hc' : d.HasCoordinates c') (s : τ) (p : Index n)
    (hs : Nonempty (Path.Homotopic.Quotient y₀ (ι (g.centre s)))) : c s p = c' s p := by
  obtain ⟨ξ⟩ := hs
  have hA : ∀ i, (((d.coset s ξ i).out : SpecialLinearGroup (Fin n) ℂ) :
      SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = d.coset s ξ i := fun i =>
    QuotientGroup.out_eq' _
  rw [hc s ξ _ hA p, hc' s ξ _ hA p]

/-- The coordinates of a generic decoration are nonzero. -/
theorem coordinates_ne_zero (d : DecoratedRepresentation g ι y₀ n) {c : τ → Index n → ℂ}
    (hd : d.IsGeneric) (hc : d.HasCoordinates c) (s : τ) (p : Index n)
    (hs : Nonempty (Path.Homotopic.Quotient y₀ (ι (g.centre s)))) : c s p ≠ 0 := by
  obtain ⟨ξ⟩ := hs
  have hA : ∀ i, (((d.coset s ξ i).out : SpecialLinearGroup (Fin n) ℂ) :
      SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = d.coset s ξ i := fun i =>
    QuotientGroup.out_eq' _
  rw [hc s ξ _ hA p]
  exact hd s ξ _ hA p.1 p.2.1

/-- Every decorated representation can be moved by every matrix to an equivalent one. -/
theorem exists_equivalent_coset (d : DecoratedRepresentation g ι y₀ n)
    (a : SpecialLinearGroup (Fin n) ℂ) (s : τ)
    (ξ : Path.Homotopic.Quotient y₀ (ι (g.centre s))) (i : Fin 4) :
    ∃ d' : DecoratedRepresentation g ι y₀ n,
      d.Equivalent d' ∧ d'.coset s ξ i = a • d.coset s ξ i :=
  ⟨{ rep := (MulAut.conj a).toMonoidHom.comp d.rep
     coset := fun t η j => a • d.coset t η j
     coset_crossing := fun f η j hj => congrArg (a • ·) (d.coset_crossing f η j hj)
     coset_equivariant := fun p t η j => by
       simp [d.coset_equivariant, ← mul_smul, mul_assoc] },
    ⟨a, fun _ => rfl, fun _ _ _ => rfl⟩, rfl⟩

/-- Every decorated representation is equivalent to itself. -/
theorem equivalent_refl (d : DecoratedRepresentation g ι y₀ n) : d.Equivalent d :=
  ⟨1, fun _ => by simp, fun _ _ _ => (one_smul _ _).symm⟩

/-- Equivariance at work: a generic decoration on eight tetrahedra has a representation that is
not trivial, and a loop with image `≠ 1` moves the coset at a vertex of the base tetrahedron. -/
theorem exists_nontrivial_decoration :
    ∃ d : DecoratedRepresentation CubeDecoration.gluing
        (ContinuousMap.id ↥(CubeDecoration.gluing.idealVerticesᶜ))
        (CubeDecoration.gluing.centre (false, false, false)) 2,
      d.IsGeneric ∧ ∃ p, d.rep p ≠ 1 ∧
        d.coset (false, false, false)
            ((FundamentalGroup.toPath p⁻¹).trans (Path.Homotopic.Quotient.refl _)) 0 ≠
          d.coset (false, false, false) (Path.Homotopic.Quotient.refl _) 0 := by
  obtain ⟨d, hg, -, ⟨p, hp, hmove⟩, -⟩ := CubeDecoration.exists_decoration
  exact ⟨d, hg, p, hp, hmove _ _ _⟩

/-- The coordinates of that decoration differ between the tetrahedra. -/
theorem exists_nonconstant_coordinates :
    ∃ d : DecoratedRepresentation CubeDecoration.gluing
        (ContinuousMap.id ↥(CubeDecoration.gluing.idealVerticesᶜ))
        (CubeDecoration.gluing.centre (false, false, false)) 2,
      ∃ c, d.HasCoordinates c ∧ ∃ t t' q, c t q ≠ c t' q := by
  obtain ⟨d, -, hc, -, h⟩ := CubeDecoration.exists_decoration
  exact ⟨d, _, hc, h⟩

/-- Over a triangulation of a manifold with collapsed boundary the representation of every
decoration sends peripheral subgroups into conjugates of `N`. -/
theorem isUnipotentOn_of_triangulation {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {τ : Type}
    {g : TetrahedralGluing τ} {h : g.space ≃ₜ BoundaryCollapse M}
    {hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices} {x₀ : M} {n : ℕ}
    (d : DecoratedRepresentation g (g.complementMap h hcone) x₀ n) :
    FundamentalGroup.IsUnipotentOn ((𝓡∂ 3).boundary M) d.rep :=
  d.isUnipotentOn_boundary

/-- Equivalence is symmetric. -/
theorem equivalent_symm {d d' : DecoratedRepresentation g ι y₀ n} (h : d.Equivalent d') :
    d'.Equivalent d := by
  obtain ⟨a, hr, hc⟩ := h
  exact ⟨a⁻¹, fun p => by rw [hr p]; group, fun t ξ i => by rw [hc, inv_smul_smul]⟩

/-- Equivalence is transitive. -/
theorem equivalent_trans {d d' d'' : DecoratedRepresentation g ι y₀ n} (h : d.Equivalent d')
    (h' : d'.Equivalent d'') : d.Equivalent d'' := by
  obtain ⟨a, hr, hc⟩ := h
  obtain ⟨b, hr', hc'⟩ := h'
  exact ⟨b * a, fun p => by rw [hr' p, hr p]; group, fun t ξ i => by rw [hc', hc, mul_smul]⟩

/-- Equivalence preserves genericity. -/
theorem isGeneric_of_equivalent {d d' : DecoratedRepresentation g ι y₀ n}
    (e : d.Equivalent d') (hd : d.IsGeneric) : d'.IsGeneric := by
  obtain ⟨a, -, ha⟩ := e
  intro s ξ A hA p hp h0
  refine hd s ξ (fun i => a⁻¹ * A i) (fun i => by
    show a⁻¹ • (A i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = _
    rw [hA, ha, inv_smul_smul]) p hp ?_
  rw [← h0]
  exact (congrArg Matrix.det (columnsMatrix_left_mul (↑a⁻¹ : Matrix (Fin n) (Fin n) ℂ)
    (fun i => (A i : Matrix (Fin n) (Fin n) ℂ)) hp)).trans <|
    (det_mul _ _).trans ((congrArg (· * _) (a⁻¹).2).trans (one_mul _))

/-- Equivalent decorations give the vertices the same subgroups of `N`, so they are equivalent in
the coarser sense through vertex stabilisers as well: if `A` represents a coset of `d`, then `a A`
represents that of `d'` and conjugates every `d'.rep p` to where `A` conjugates `d.rep p`. -/
theorem equivalent_vertexSubgroup {d d' : DecoratedRepresentation g ι y₀ n} (h : d.Equivalent d') :
    ∃ a : SpecialLinearGroup (Fin n) ℂ, ∀ t ξ i (A : SpecialLinearGroup (Fin n) ℂ),
      (A : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = d.coset t ξ i →
      ((a * A : SpecialLinearGroup (Fin n) ℂ) : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) =
          d'.coset t ξ i ∧
        ∀ p, (a * A)⁻¹ * d'.rep p * (a * A) = A⁻¹ * d.rep p * A := by
  obtain ⟨a, hr, hc⟩ := h
  exact ⟨a, fun t ξ i A hA => ⟨by rw [hc, ← hA]; rfl, fun p => by rw [hr p]; group⟩⟩

/-- For `n = 2` the coordinates of every decoration satisfy the Ptolemy relation, in the order
of columns and signs that the variety asks. -/
theorem hasCoordinates_relation_two (d : DecoratedRepresentation g ι y₀ 2) {c : τ → Index 2 → ℂ}
    (hc : d.HasCoordinates c) (t : τ) (ξ : Path.Homotopic.Quotient y₀ (ι (g.centre t)))
    (α : SubsimplexIndex 2) :
    c t (α.point 0 3 (by decide)) * c t (α.point 1 2 (by decide)) +
        c t (α.point 0 1 (by decide)) * c t (α.point 2 3 (by decide)) =
      c t (α.point 0 2 (by decide)) * c t (α.point 1 3 (by decide)) := by
  obtain rfl : α = ⟨![0, 0, 0, 0], by decide⟩ := by revert α; decide
  have h : ∀ (p : Index 2) (u : Fin 4 → ℕ) (hu : p.1 = u), c t p =
      (columnsMatrix (fun i => ((d.coset t ξ i).out : Matrix (Fin 2) (Fin 2) ℂ)) u
        (hu ▸ p.2.1)).det := by
    rintro p u rfl
    exact hc t ξ _ (fun i => QuotientGroup.out_eq' _) p
  rw [h _ ![1, 0, 0, 1] (by decide), h _ ![0, 1, 1, 0] (by decide), h _ ![1, 1, 0, 0] (by decide),
    h _ ![0, 0, 1, 1] (by decide), h _ ![1, 0, 1, 0] (by decide), h _ ![0, 1, 0, 1] (by decide)]
  norm_num [columnsMatrix_two, det_fin_two]
  ring

/-- Vertices that the gluing identifies are one vertex of the lifted triangulation: over a simply
connected space an edge that closes up into a loop has one coset at both of its ends, so the
determinant on it vanishes. -/
theorem det_loop_edge_eq_zero {τ : Type} {g : TetrahedralGluing τ} (f : τ × Fin 4)
    (hf : f.2 ≠ 2) (hself : (g.partner f).1 = f.1) (hloop : g.vertexMap f 2 = 1)
    (d : DecoratedRepresentation g (ContinuousMap.const _ PUnit.unit) PUnit.unit 2)
    (ξ : Path.Homotopic.Quotient PUnit.unit PUnit.unit)
    (A : Fin 4 → SpecialLinearGroup (Fin 2) ℂ)
    (hA : ∀ i, (A i : SpecialLinearGroup (Fin 2) ℂ ⧸ unipotentSubgroup 2) = d.coset f.1 ξ i) :
    (columnsMatrix (fun i => (A i : Matrix (Fin 2) (Fin 2) ℂ)) ![0, 1, 1, 0] rfl).det = 0 := by
  have hmove : ∀ t, t = f.1 → ∀ (ξ' : Path.Homotopic.Quotient PUnit.unit PUnit.unit) (i : Fin 4),
      d.coset t ξ' i = d.coset f.1 ξ i := by
    rintro t rfl ξ' i
    rw [Subsingleton.elim ξ' ξ]
  have h : d.coset f.1 ξ 1 = d.coset f.1 ξ 2 := by
    have := d.coset_crossing f ξ 2 (Ne.symm hf)
    rwa [hloop, hmove _ hself] at this
  refine (det_columnsMatrix_of_eq (t := ![0, 1, 1, 0])
    (B := fun i => A (if i = 1 then 2 else i)) (fun i => by
      by_cases hi : i = 1
      · subst hi
        rw [if_pos rfl, hA, hA, h]
      · rw [if_neg hi]) rfl).trans ?_
  rw [(columnsMatrix_two _).2.2.2.2.2.2.2.1, det_fin_two]
  simp [mul_comm]

/-- A decoration is determined by the representation and the cosets at one chosen lift of each
vertex: two decorations of one representation that agree at a set of corners of chosen lifts,
one at least in each class of identified corners, agree everywhere. -/
theorem eq_of_chosen_lifts {d d' : DecoratedRepresentation g ι y₀ n} (hrep : d.rep = d'.rep)
    (S : Set (τ × Fin 4)) (ξ₀ : ∀ c ∈ S, Path.Homotopic.Quotient y₀ (ι (g.centre c.1)))
    (hS : ∀ c, ∃ b ∈ S, Relation.EqvGen (fun a b : τ × Fin 4 => ∃ e, e ≠ a.2 ∧
      b = ((g.partner (a.1, e)).1, g.vertexMap (a.1, e) a.2)) b c)
    (h : ∀ c (hc : c ∈ S), d.coset c.1 (ξ₀ c hc) c.2 = d'.coset c.1 (ξ₀ c hc) c.2)
    (t : τ) (ξ : Path.Homotopic.Quotient y₀ (ι (g.centre t))) (i : Fin 4) :
    d.coset t ξ i = d'.coset t ξ i := by
  let P : τ × Fin 4 → Prop := fun c => ∀ η, d.coset c.1 η c.2 = d'.coset c.1 η c.2
  obtain ⟨b, hb, hbc⟩ := hS (t, i)
  suffices P b ↔ P (t, i) by
    refine this.1 (fun η => ?_) ξ
    let z : FundamentalGroup Y y₀ := FundamentalGroup.fromPath (η.trans (ξ₀ b hb).symm)
    have e : (FundamentalGroup.toPath z⁻¹⁻¹).trans (ξ₀ b hb) = η := by
      simp [z, Path.Homotopic.Quotient.trans_assoc]
    rw [← e, d.coset_equivariant, d'.coset_equivariant, hrep, h b hb]
  clear hb
  generalize (t, i) = c₀ at hbc ⊢
  induction hbc with
  | rel a c hac =>
    obtain ⟨e, he, rfl⟩ := hac
    let x : Path.Homotopic.Quotient (ι (g.centre a.1)) (ι (g.centre (g.partner (a.1, e)).1)) :=
      ⟦(g.crossing (a.1, e)).map ι.continuous⟧
    refine ⟨fun ha η => ?_, fun hc η => ?_⟩
    · have e' : (η.trans x.symm).trans x = η := by simp [Path.Homotopic.Quotient.trans_assoc]
      rw [← e', d.coset_crossing (a.1, e) _ a.2 he.symm, d'.coset_crossing (a.1, e) _ a.2 he.symm]
      exact ha _
    · rw [← d.coset_crossing (a.1, e) η a.2 he.symm, ← d'.coset_crossing (a.1, e) η a.2 he.symm]
      exact hc _
  | refl a => exact Iff.rfl
  | symm a c _ ih => exact ih.symm
  | trans a c b' _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The normaliser of `N` moves the decorations of a representation: a choice of one of its
elements at each class of identified corners multiplies the cosets from the right. -/
theorem exists_normalizer_translate (d : DecoratedRepresentation g ι y₀ n)
    (x : τ × Fin 4 → Subgroup.normalizer (unipotentSubgroup n : Set (SpecialLinearGroup (Fin n) ℂ)))
    (hx : ∀ (f : τ × Fin 4) (i : Fin 4), i ≠ f.2 →
      x ((g.partner f).1, g.vertexMap f i) = x (f.1, i)) :
    ∃ d' : DecoratedRepresentation g ι y₀ n, d'.rep = d.rep ∧
      ∀ t ξ i (A : SpecialLinearGroup (Fin n) ℂ),
        (A : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = d.coset t ξ i →
          d'.coset t ξ i = ((A * x (t, i) : SpecialLinearGroup (Fin n) ℂ) :) := by
  let R : Subgroup.normalizer (unipotentSubgroup n : Set (SpecialLinearGroup (Fin n) ℂ)) →
      SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n →
      SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n :=
    fun u => Quotient.map' (fun a => a * (u : SpecialLinearGroup (Fin n) ℂ)) fun a b hab => by
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      have := (Subgroup.mem_normalizer_iff'.1 u.2 ((u : SpecialLinearGroup (Fin n) ℂ)⁻¹ *
        (a⁻¹ * b))).2 (by simpa [← mul_assoc] using hab)
      simpa [mul_assoc] using this
  refine ⟨{ rep := d.rep
            coset := fun t ξ i => R (x (t, i)) (d.coset t ξ i)
            coset_crossing := fun f ξ i hi => by rw [d.coset_crossing f ξ i hi, hx f i hi]
            coset_equivariant := fun p t ξ i => by
              rw [d.coset_equivariant]
              induction d.coset t ξ i using QuotientGroup.induction_on with | _ a => ?_
              exact congrArg QuotientGroup.mk (mul_assoc (d.rep p) a _) },
    rfl, fun t ξ i A hA => ?_⟩
  show R (x (t, i)) (d.coset t ξ i) = _
  rw [← hA]
  rfl

open TruncatedDoubleFour (Manifold triangulation)

/-- The cone points of the doubled truncated tetrahedron come from vertices. -/
theorem doubleCone : BoundaryCollapse.conePoints Manifold ⊆
    triangulation.homeo '' triangulation.gluing.idealVertices :=
  triangulation.image_vertices.symm.subset

/-- The base point: the centre of the first tetrahedron. -/
def basePoint : Manifold :=
  triangulation.gluing.complementMap triangulation.homeo doubleCone
    (triangulation.gluing.centre (0 : Fin 2))

/-- Four representatives whose first columns are `(1, 0)`, `(0, 1)`, `(1, 1)`, `(1, -1)`. -/
def lines : Fin 4 → SpecialLinearGroup (Fin 2) ℂ :=
  ![⟨!![1, 0; 0, 1], by simp [det_fin_two]⟩, ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩,
    ⟨!![1, 0; 1, 1], by simp [det_fin_two]⟩, ⟨!![1, 0; -1, 1], by simp [det_fin_two]⟩]

/-- The matrices of the representatives. -/
theorem lines_val :
    (lines 0 : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; 0, 1] ∧
    (lines 1 : Matrix (Fin 2) (Fin 2) ℂ) = !![0, -1; 1, 0] ∧
    (lines 2 : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; 1, 1] ∧
    (lines 3 : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; -1, 1] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The trivial representation decorated by the cosets of given representatives. -/
def constantDecoration (q : Fin 4 → SpecialLinearGroup (Fin 2) ℂ) :
    DecoratedRepresentation triangulation.gluing
      (triangulation.gluing.complementMap triangulation.homeo doubleCone) basePoint 2 where
  rep := 1
  coset _ _ i := q i
  coset_crossing _ _ _ _ := rfl
  coset_equivariant _ _ _ _ := by simp

/-- The coordinates of the four lines. -/
def linesValue (p : Index 2) : ℂ :=
  (-1) ^ (p.1 0 * p.1 3 + p.1 1 * p.1 2 + p.1 1 * p.1 3) * (-2) ^ (p.1 2 * p.1 3)

/-- The last two entries of a tuple of four. -/
theorem tuple_four {α : Type*} (a b c d : α) : ![a, b, c, d] 2 = c ∧ ![a, b, c, d] 3 = d :=
  ⟨rfl, rfl⟩

/-- The tuples of sum `2`. -/
theorem cases_two (p : Fin 4 → ℕ) (hp : ∑ i, p i = 2) :
    p = ![2, 0, 0, 0] ∨ p = ![0, 2, 0, 0] ∨ p = ![0, 0, 2, 0] ∨ p = ![0, 0, 0, 2] ∨
    p = ![1, 1, 0, 0] ∨ p = ![1, 0, 1, 0] ∨ p = ![1, 0, 0, 1] ∨ p = ![0, 1, 1, 0] ∨
    p = ![0, 1, 0, 1] ∨ p = ![0, 0, 1, 1] := by
  have key : ∀ a b c d : Fin 3, (a : ℕ) + b + c + d = 2 →
      (![(a : ℕ), b, c, d] : Fin 4 → ℕ) ∈ [![2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 2, 0],
        ![0, 0, 0, 2], ![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1], ![0, 1, 1, 0], ![0, 1, 0, 1],
        ![0, 0, 1, 1]] := by decide
  have h4 : p 0 + p 1 + p 2 + p 3 = 2 := by rwa [Fin.sum_univ_four] at hp
  have := key ⟨p 0, by omega⟩ ⟨p 1, by omega⟩ ⟨p 2, by omega⟩ ⟨p 3, by omega⟩ h4
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rwa [show p = ![p 0, p 1, p 2, p 3] from funext fun i => by fin_cases i <;> rfl]

/-- The four lines give a generic decoration of the trivial representation. -/
theorem lines_isGeneric : (constantDecoration lines).IsGeneric := by
  intro s ξ A hA p hp
  rw [det_columnsMatrix_of_eq hA hp]
  rcases cases_two p hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [columnsMatrix_two, lines_val, det_fin_two, tuple_four]

/-- Its coordinates. -/
theorem lines_hasCoordinates :
    (constantDecoration lines).HasCoordinates fun _ p => linesValue p := by
  intro s ξ A hA p
  rw [det_columnsMatrix_of_eq hA p.2.1]
  obtain ⟨p, hp, hne⟩ := p
  rcases cases_two p hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl (hne 0)
  · exact absurd rfl (hne 1)
  · exact absurd rfl (hne 2)
  · exact absurd rfl (hne 3)
  all_goals norm_num [linesValue, columnsMatrix_two, lines_val, det_fin_two, tuple_four]

/-- The coordinates are a point of the Ptolemy variety. -/
theorem linesValue_mem :
    (fun (_ : Fin 2) p => linesValue p) ∈ variety triangulation.gluing 2 := by
  refine ⟨fun f b c _ _ h => h,
    fun _ p => mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)),
    fun f p q _ hq => ?_, fun _ α => ?_⟩
  · obtain rfl : p = q := Subtype.ext (funext fun k => (hq k).symm)
    rfl
  · have h := α.2
    simp only [Fin.sum_univ_four] at h
    have h0 : ∀ k, (α.1 k : ℕ) = 0 := fun k => by fin_cases k <;> simp <;> omega
    simp [linesValue, SubsimplexIndex.point, h0]
    norm_num

/-- The four lines on the boundary: the trivial representation is boundary-unipotent. -/
theorem lines_isUnipotentOn :
    FundamentalGroup.IsUnipotentOn ((𝓡∂ 3).boundary Manifold) (constantDecoration lines).rep :=
  fun _ _ => ⟨1, fun z _ => by simp [constantDecoration]⟩

/-- One coset at all vertices is not generic: two equal columns. -/
theorem one_not_isGeneric : ¬ (constantDecoration fun _ => 1).IsGeneric := by
  intro hg
  refine hg (0 : Fin 2) ⟦Path.refl _⟧ (fun _ => 1) (fun _ => rfl) ![1, 1, 0, 0] rfl ?_
  norm_num [columnsMatrix_two, det_fin_two]

/-- The two decorations are not equivalent, one being generic and the other not. -/
theorem lines_not_equivalent :
    ¬ (constantDecoration lines).Equivalent (constantDecoration fun _ => 1) := by
  intro e
  have hc := hasCoordinates_of_equivalent e lines_hasCoordinates
  have := hc (0 : Fin 2) ⟦Path.refl _⟧ (fun _ => 1) (fun _ => rfl) ⟨![1, 1, 0, 0], by decide⟩
  norm_num [linesValue, columnsMatrix_two, det_fin_two, tuple_four] at this

/-- Moving the four lines by one matrix gives an equivalent decoration. -/
theorem moved_lines_equivalent (a : SpecialLinearGroup (Fin 2) ℂ) :
    (constantDecoration lines).Equivalent (constantDecoration fun i => a * lines i) :=
  ⟨a, fun _ => by simp [constantDecoration], fun _ _ _ => rfl⟩

end Ptolemy.Sanity

end
