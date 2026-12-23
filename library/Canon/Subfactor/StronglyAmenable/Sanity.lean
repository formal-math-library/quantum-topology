import Canon.Subfactor.StronglyAmenable
import Canon.Subfactor.StandardInvariant.Sanity
import Canon.LambdaLattice.StronglyAmenable.Sanity
import Canon.VonNeumann.Hyperfinite.Sanity
import Canon.Subfactor.Witnesses.DiagonalHyperfinite
import Canon.VonNeumann.Witnesses.UncountableGroup
import Canon.Lemmas.VonNeumann.TypeI
import Canon.PrincipalGraph.Pointed.Sanity
import Canon.Lemmas.LambdaLattice.ExtremalFactor
import Canon.Lemmas.Subfactor.JonesTowerConjugate
import Canon.Lemmas.Subfactor.ProjectionGraph

/-!
# Tests for strongly amenable subfactors

* An inclusion with a strongly amenable standard invariant, that is, a tracial λ-lattice whose
  trace is extremal on both unions `⋃ j, A 0 j` and `⋃ j, A 1 j`, is strongly amenable.
* The notion does not depend on the Jones tower, nor on the universe of its ambient algebra.
* The principal graph of the tower is that of a tracial standard invariant.
  In terms of any standard invariant `G` with its trace, the inclusion is a strongly amenable
  subfactor exactly when the two algebras are hyperfinite, the square of the norm of the
  principal graph is the index `[M : N]`, and the trace is extremal on the whole of the union.
* In a Jones tower of a strongly amenable subfactor, every positive trace on the union of the
  relative commutants `N' ∩ M_j` dominated by the trace of the tower is a multiple of it, and
  that union has no central projection besides `0` and `1`.
* The model algebra: in every Jones tower, extremal or not, the trace is extremal on the union of
  the relative commutants exactly when that union generates a factor in the representation of
  the trace.
* In the terms of a standard invariant: in a representation of the trace of a standard invariant, the images of
  the relative commutants `N' ∩ M_j` generate a von Neumann algebra, the source's `M^st`, and
  the inclusion is a strongly amenable subfactor exactly when its two algebras are hyperfinite,
  the principal graph is amenable and that algebra is a factor; such a representation exists.
* Examples: a hyperfinite factor of type II₁ in itself; in the `n × n` matrices over it; the
  twisted diagonal inclusion in the `2 × 2` matrices, of index `4` and of infinite depth; all as
  closed instances over the von Neumann algebra of the finitary permutations of `ℕ`.
* The square of the norm of the principal graph is at most the index, whatever the inclusion, and
  the first relative commutant of a strongly amenable subfactor need not be a factor.
* A strongly amenable subfactor is an inclusion of hyperfinite factors of type II₁ of finite
  index, and the notion passes to conjugate inclusions.
* The numbers of edges of the principal graph do not depend on the representatives chosen.
* At depth one every projection of `N' ∩ M` is new, so it gives a vertex of the graph.
* Every inclusion of finite index has a standard invariant on an algebra of the lowest universe,
  and two inclusions have all such invariants isomorphic exactly when some pair is.
* Non-examples: a factor of type II₁ that is not hyperfinite, in itself, although its standard
  invariant passes both conditions; an inclusion of infinite index; the algebra of all operators
  in itself; an inclusion whose standard invariant is not amenable, such as one isomorphic to the Temperley-Lieb lattice of modulus `3`.
-/

namespace Subfactor

namespace StronglyAmenableSanity

open LambdaLattice JonesAmplification MatrixAmplification

open scoped ENNReal InnerProductSpace

universe u w

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### The notion in terms of a standard invariant -/

/-- The two conditions do not depend on the Jones tower: in every tower of the inclusion, in an
algebra of any universe, the squared norm of the principal graph is the index and the trace is
extremal on the union of the relative commutants, exactly when the hyperfinite inclusion is
strongly amenable. -/
theorem isStronglyAmenable_iff_of_isJonesTower {N M : VonNeumannAlgebra H} {B : Type u} [Ring B]
    [StarRing B] [Algebra ℂ B] [StarModule ℂ B] {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B}
    {tr : B →ₗ[ℂ] ℂ} (hT : IsJonesTower N M T e tr) :
    IsStronglyAmenable N M ↔ N.IsHyperfiniteB ∧ M.IsHyperfiniteB ∧
      (principalGraphOfTower hT).graphNorm ^ 2 = VonNeumannAlgebra.jonesIndex N M ∧
        IsExtremalTraceOn tr (⨆ j, relativeCommutant (T 0) (T j)) := by
  constructor
  · rintro ⟨-, -, -, -, hN, hM, B₂, _, _, _, _, T₂, e₂, tr₂, hT₂, hg, he⟩
    obtain ⟨h1, h2⟩ := graphNorm_and_isExtremalTraceOn_congr hT₂ hT
    exact ⟨hN, hM, h1 ▸ hg, h2.1 he⟩
  · rintro ⟨hN, hM, hg, he⟩
    obtain ⟨B₂, i₁, i₂, i₃, i₄, T₂, e₂, tr₂, hT₂⟩ := exists_isJonesTower_of_jonesIndex_ne_top
      hT.isIIOneFactor_fst hT.isIIOneFactor_snd hT.le hT.index_ne_top
    obtain ⟨h1, h2⟩ := graphNorm_and_isExtremalTraceOn_congr hT hT₂
    exact ⟨hT.isIIOneFactor_fst, hT.isIIOneFactor_snd, hT.le, hT.index_ne_top, hN, hM,
      B₂, i₁, i₂, i₃, i₄, T₂, e₂, tr₂, hT₂, h1 ▸ hg, h2.1 he⟩

/-- The graph read off a tower by new projections is the principal graph of a λ-lattice: for the
algebras `A 0 k` and Jones projections of a λ-lattice the two are the same graph. -/
theorem projectionGraph_eq_principalGraph {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] (G : LambdaLattice 𝔄) :
    projectionGraph (fun k => G.alg 0 k) G.e G.isMinimalProjection_one = G.principalGraph :=
  rfl

/-- Extremality among traces is the extremality of the trace of a λ-lattice. -/
theorem isExtremalTraceOn_tr_iff {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] (G : LambdaLattice 𝔄) (S : StarSubalgebra ℂ 𝔄) :
    IsExtremalTraceOn G.tr S ↔ G.IsExtremalOn S :=
  Iff.rfl

/-- An inclusion whose standard invariant is the λ-lattice of commuting squares under a tracial
λ-lattice `G`, on an algebra of any universe, is a strongly amenable subfactor exactly when its
two algebras are hyperfinite, `G` is amenable, and the trace of `G` is extremal on the union of
the algebras `A 0 j`. -/
theorem isStronglyAmenable_iff {N M : VonNeumannAlgebra H} {𝔄 : Type u} [Ring 𝔄]
    [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {G : LambdaLattice 𝔄}
    (hG : IsStandardInvariant N M G.toCommutingSquareLattice) :
    IsStronglyAmenable N M ↔
      N.IsHyperfiniteB ∧ M.IsHyperfiniteB ∧ G.IsAmenable ∧ G.IsExtremalOn (G.core 0) :=
  isStronglyAmenable_iff_of_isStandardInvariant hG

/-- Every tracial λ-lattice, on an algebra of any universe, whose λ-lattice of commuting squares
is a standard invariant of a strongly amenable subfactor is amenable and has its trace extremal
on the first union. -/
theorem isAmenable_and_isExtremalOn_of_isStandardInvariant {N M : VonNeumannAlgebra H}
    (h : IsStronglyAmenable N M) {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {G : LambdaLattice 𝔄}
    (hG : IsStandardInvariant N M G.toCommutingSquareLattice) :
    G.IsAmenable ∧ G.IsExtremalOn (G.core 0) :=
  ((isStronglyAmenable_iff hG).1 h).2.2

/-- A tracial standard invariant that is strongly amenable, with the trace extremal on the unions
of the algebras `A 0 j` and of the algebras `A 1 j`, makes an inclusion of hyperfinite algebras
strongly amenable. -/
theorem of_lambdaLattice_isStronglyAmenable {N M : VonNeumannAlgebra H} {𝔄 : Type u} [Ring 𝔄]
    [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {G : LambdaLattice 𝔄}
    (hG : IsStandardInvariant N M G.toCommutingSquareLattice) (hN : N.IsHyperfiniteB)
    (hM : M.IsHyperfiniteB) (h : G.IsStronglyAmenable) : IsStronglyAmenable N M :=
  (isStronglyAmenable_iff hG).2 ⟨hN, hM, h.1, h.2.1⟩

/-! ### The two conditions in the terms of the inclusion -/

/-- The first condition: the square of the norm of the principal graph of every standard
invariant of a strongly amenable subfactor is the index `[M : N]`. -/
theorem sq_graphNorm_eq_jonesIndex {N M : VonNeumannAlgebra H}
    (h : IsStronglyAmenable N M) {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {G : LambdaLattice 𝔄}
    (hG : IsStandardInvariant N M G.toCommutingSquareLattice) :
    G.principalGraph.graphNorm ^ 2 = VonNeumannAlgebra.jonesIndex N M := by
  rw [StandardInvariantSanity.jonesIndex_eq hG]
  exact (isAmenable_and_isExtremalOn_of_isStandardInvariant h hG).1

/-- **The definition in the terms of its source.** Let `G` be a standard invariant of `N ⊆ M`
with its trace. Then `N ⊆ M` is a strongly amenable subfactor exactly when `N` and `M` are
hyperfinite, the square of the norm of the principal graph is the index `[M : N]`, and the trace
is extremal on the whole algebra of `G`, the union of the relative commutants `N' ∩ M_j`. -/
theorem isStronglyAmenable_iff_sq_graphNorm_eq_jonesIndex {N M : VonNeumannAlgebra H}
    {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {G : LambdaLattice 𝔄}
    (hG : IsStandardInvariant N M G.toCommutingSquareLattice) :
    IsStronglyAmenable N M ↔ N.IsHyperfiniteB ∧ M.IsHyperfiniteB ∧
      G.principalGraph.graphNorm ^ 2 = VonNeumannAlgebra.jonesIndex N M ∧ G.IsExtremalOn ⊤ := by
  rw [isStronglyAmenable_iff hG, StandardInvariantSanity.jonesIndex_eq hG,
    LambdaLattice.StronglyAmenableSanity.core_zero]
  rfl

/-- The second condition, in the standard invariant: every linear functional `ψ` on the algebra
of a standard invariant of a strongly amenable subfactor with `ψ (x * y) = ψ (y * x)` and
`0 ≤ ψ (star x * x) ≤ tr (star x * x)` is `ψ 1` times the trace. -/
theorem eq_mul_tr {N M : VonNeumannAlgebra H} (h : IsStronglyAmenable N M)
    {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {G : LambdaLattice 𝔄}
    (hG : IsStandardInvariant N M G.toCommutingSquareLattice) (ψ : 𝔄 →ₗ[ℂ] ℂ)
    (hψ : ∀ x y, ψ (x * y) = ψ (y * x))
    (hd : ∀ x, ∃ r ∈ Set.Icc (0 : ℝ) (G.tr (star x * x)).re, ψ (star x * x) = r) (x : 𝔄) :
    ψ x = ψ 1 * G.tr x := by
  have he := (isAmenable_and_isExtremalOn_of_isStandardInvariant h hG).2
  have hx : x ∈ G.core 0 := by
    rw [LambdaLattice.StronglyAmenableSanity.core_zero]
    exact StarSubalgebra.mem_top
  exact LambdaLattice.StronglyAmenableSanity.apply_eq_of_isExtremalOn he
    (ψ.comp (G.core 0).subtype.toLinearMap) (fun a b => hψ a b) (fun a => hd a) ⟨x, hx⟩

/-- The second condition as factoriality: the algebra of a standard invariant of a strongly
amenable subfactor, the union of the relative commutants `N' ∩ M_j`, has no central projection
other than `0` and `1`. -/
theorem eq_zero_or_eq_one_of_central {N M : VonNeumannAlgebra H}
    (h : IsStronglyAmenable N M) {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {G : LambdaLattice 𝔄}
    (hG : IsStandardInvariant N M G.toCommutingSquareLattice) {p : 𝔄} (hp : IsStarProjection p)
    (hc : ∀ x, p * x = x * p) : p = 0 ∨ p = 1 := by
  have he := (isAmenable_and_isExtremalOn_of_isStandardInvariant h hG).2
  refine LambdaLattice.StronglyAmenableSanity.eq_zero_or_eq_one_of_isExtremalOn he ?_ hp
    fun x _ => hc x
  rw [LambdaLattice.StronglyAmenableSanity.core_zero]
  exact StarSubalgebra.mem_top

/-- **The second condition in a Jones tower.** A strongly amenable subfactor `N ⊆ M` has a Jones
tower `T 0 ⊆ T 1 ⊆ …` with trace `tr` in which the trace is extremal on the union of the relative
commutants `(T 0)' ∩ T j`: every linear functional `ψ` on that union with
`ψ (x * y) = ψ (y * x)` and `0 ≤ ψ (star x * x) ≤ tr (star x * x)` is `ψ 1` times the trace. -/
theorem exists_isJonesTower_forall_eq_mul_tr {N M : VonNeumannAlgebra H}
    (h : IsStronglyAmenable N M) :
    ∃ (B : Type w) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
      (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ), IsJonesTower N M T e tr ∧
        ∀ ψ : (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B) →ₗ[ℂ] ℂ,
          (∀ x y, ψ (x * y) = ψ (y * x)) →
          (∀ x : (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B),
            ∃ r ∈ Set.Icc (0 : ℝ) (tr (star x * x : B)).re, ψ (star x * x) = r) →
          ∀ x, ψ x = ψ 1 * tr x := by
  obtain ⟨-, -, -, -, -, -, B, i₁, i₂, i₃, i₄, T, e, tr, hT, -, he⟩ := h
  refine ⟨B, i₁, i₂, i₃, i₄, T, e, tr, hT, fun ψ hψ hd x => ?_⟩
  obtain ⟨c, hc⟩ := he ψ hψ hd
  have h1 := hc 1
  rw [OneMemClass.coe_one, hT.isAlgebraic.tr_one, mul_one] at h1
  rw [hc x, h1]

/-- The square of the norm of the principal graph is never more than the index, so that amenability
asks equality in an inequality that always holds. -/
theorem sq_graphNorm_le_jonesIndex {N M : VonNeumannAlgebra H} {𝔄 : Type u} [Ring 𝔄]
    [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {G : LambdaLattice 𝔄}
    (hG : IsStandardInvariant N M G.toCommutingSquareLattice) :
    G.principalGraph.graphNorm ^ 2 ≤ VonNeumannAlgebra.jonesIndex N M := by
  rw [StandardInvariantSanity.jonesIndex_eq hG]
  exact G.graphNorm_principalGraph_sq_le

/-! ### Examples -/

/-- A hyperfinite factor of type II₁ in itself is strongly amenable: its standard invariant is
the trivial λ-lattice. -/
theorem isStronglyAmenable_self {M : VonNeumannAlgebra H} (hM : M.IsIIOneFactor)
    (hMf : M.IsHyperfiniteB) : IsStronglyAmenable M M :=
  (isStronglyAmenable_iff (StandardInvariantSanity.isStandardInvariant_trivial hM)).2
    ⟨hMf, hMf, LambdaLattice.StronglyAmenableSanity.isStronglyAmenable_trivial.1,
      LambdaLattice.StronglyAmenableSanity.isStronglyAmenable_trivial.2.1⟩

/-- A closed instance: the von Neumann algebra of the group of finitary permutations of `ℕ`,
which is a hyperfinite factor of type II₁, in itself. -/
theorem isStronglyAmenable_self_groupVN_finitaryPerm :
    IsStronglyAmenable (GroupVonNeumann.groupVN GroupVonNeumann.finitaryPerm)
      (GroupVonNeumann.groupVN GroupVonNeumann.finitaryPerm) :=
  isStronglyAmenable_self GroupVonNeumann.isIIOneFactor_groupVN_finitaryPerm
    VonNeumannAlgebra.isHyperfinite_groupVN_finitaryPerm

/-- A hyperfinite factor `M₀` of type II₁, sitting diagonally in the `n × n` matrices over it, is
strongly amenable: the two algebras are hyperfinite and the standard invariant is the tensor
λ-lattice of modulus `n`. -/
theorem isStronglyAmenable_matrixAlgebra (n : ℕ) [NeZero n] {M₀ : VonNeumannAlgebra H}
    (hM₀ : M₀.IsIIOneFactor) (hM₀f : M₀.IsHyperfiniteB) :
    IsStronglyAmenable (diagonalAlgebra (Fin n) M₀) (matrixAlgebra (Fin n) M₀) :=
  (isStronglyAmenable_iff (StandardInvariantSanity.isStandardInvariant_tensorLattice n hM₀)).2
    ⟨isHyperfinite_diagonalAlgebra (Fin n) hM₀f, isHyperfinite_matrixAlgebra (Fin n) hM₀f,
      (LambdaLattice.StronglyAmenableSanity.isStronglyAmenable_tensorLattice n).1,
      (LambdaLattice.StronglyAmenableSanity.isStronglyAmenable_tensorLattice n).2.1⟩

/-- A closed instance: the von Neumann algebra of the group of finitary permutations of `ℕ` in
the `2 × 2` matrices over it, an inclusion of hyperfinite factors of type II₁ of index `4`. -/
theorem isStronglyAmenable_matrixAlgebra_groupVN_finitaryPerm :
    IsStronglyAmenable
      (diagonalAlgebra (Fin 2) (GroupVonNeumann.groupVN GroupVonNeumann.finitaryPerm))
      (matrixAlgebra (Fin 2) (GroupVonNeumann.groupVN GroupVonNeumann.finitaryPerm)) :=
  isStronglyAmenable_matrixAlgebra 2 GroupVonNeumann.isIIOneFactor_groupVN_finitaryPerm
    VonNeumannAlgebra.isHyperfinite_groupVN_finitaryPerm

/-! ### Infinite depth -/

/-- Strong amenability at infinite depth, with the line `A_∞^{(1)}` as principal graph. An
inclusion of hyperfinite algebras whose standard invariant is isomorphic to the torus λ-lattice
is strongly amenable; its index is `4`, its standard invariant has infinite depth, and its
principal graph is the line infinite in both directions: the vertices are the integers, the base
vertex is `0`, and two integers are joined by one edge when they differ by `1`. -/
theorem isStronglyAmenable_of_isomorphic_torusLattice {N M : VonNeumannAlgebra H}
    (hN : N.IsHyperfiniteB) (hM : M.IsHyperfiniteB) {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄]
    [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {G : LambdaLattice 𝔄}
    (hG : IsStandardInvariant N M G.toCommutingSquareLattice) (hGT : G.Isomorphic torusLattice) :
    IsStronglyAmenable N M ∧ VonNeumannAlgebra.jonesIndex N M = 4 ∧ ¬ G.HasFiniteDepth ∧
      G.principalGraph.Isomorphic
        ({ adj := fun v w => if v + 1 = w ∨ w + 1 = v then 1 else 0
           adj_comm := fun _ _ => if_congr or_comm rfl rfl
           base := 0 } : PointedGraph ℤ) := by
  have hiso := LambdaLattice.StronglyAmenableSanity.principalGraph_isomorphic_of_isomorphic hGT
  refine ⟨of_lambdaLattice_isStronglyAmenable hG hN hM (
    (LambdaLattice.StronglyAmenableSanity.isStronglyAmenable_iff_of_isomorphic hGT).2
      LambdaLattice.StronglyAmenableSanity.isStronglyAmenable_torusLattice), ?_, fun hfin => ?_,
    PointedGraph.isomorphic_trans hiso torusLattice_principalGraph_isomorphic⟩
  · rw [StandardInvariantSanity.jonesIndex_eq hG, toCommutingSquareLattice_modulus,
      hGT.modulus_eq, torusLattice_modulus]
    norm_num
  · obtain ⟨e, -, -⟩ := hiso
    have hfin' : Finite G.PrincipalVertex := hfin
    exact torusLattice_not_hasFiniteDepth (Finite.of_equiv _ e)

/-- The two algebras of the twisted diagonal inclusion of the von Neumann algebra of the finitary
permutations of `ℕ` are hyperfinite. -/
theorem isHyperfinite_twisted :
    TwistedTower.twistedSmall.IsHyperfiniteB ∧ TwistedTower.twistedLarge.IsHyperfiniteB := by
  have hfin := VonNeumannAlgebra.isHyperfinite_groupVN_finitaryPerm
  exact ⟨isHyperfinite_diagonalAlgebra (Fin 2) hfin,
    isHyperfinite_matrices (isIsometryFamily_twist (isIsometryFamily_summand (Fin 2) _)
      (by rw [star_star]; exact GroupVonNeumann.leftRegular_mul_star_self _)
      (by rw [star_star]; exact GroupVonNeumann.star_leftRegular_mul_self _) _) hfin⟩

/-- **A strongly amenable inclusion of infinite depth.** Let `θ` be the automorphism of the
hyperfinite factor `L(S_∞)` of the finitary permutations of `ℕ` given by conjugation with the
left translation by a shift; no power of `θ` is inner. The inclusion
`{diag (x, θ x)} ⊆ M_2(L(S_∞))` is strongly amenable, of index `4`: the two algebras are
hyperfinite and the standard invariant is the torus λ-lattice. -/
theorem isStronglyAmenable_twisted :
    IsStronglyAmenable TwistedTower.twistedSmall TwistedTower.twistedLarge ∧
      VonNeumannAlgebra.jonesIndex TwistedTower.twistedSmall TwistedTower.twistedLarge = 4 := by
  have h := isStronglyAmenable_of_isomorphic_torusLattice isHyperfinite_twisted.1
    isHyperfinite_twisted.2 StandardInvariantSanity.isStandardInvariant_torusLattice
    (LambdaLattice.Isomorphic.refl _)
  exact ⟨h.1, h.2.1⟩

/-- The twisted diagonal inclusion has infinite depth: the principal graph of every standard
invariant of it is the line infinite in both directions, the graph `A_∞^{(1)}`, and has
infinitely many vertices. -/
theorem principalGraph_isomorphic_of_isStandardInvariant_twisted {𝔄 : Type u} [Ring 𝔄]
    [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {G : LambdaLattice 𝔄}
    (hG : IsStandardInvariant TwistedTower.twistedSmall TwistedTower.twistedLarge
      G.toCommutingSquareLattice) :
    ¬ G.HasFiniteDepth ∧ G.principalGraph.Isomorphic
      ({ adj := fun v w => if v + 1 = w ∨ w + 1 = v then 1 else 0
         adj_comm := fun _ _ => if_congr or_comm rfl rfl
         base := 0 } : PointedGraph ℤ) :=
  (isStronglyAmenable_of_isomorphic_torusLattice isHyperfinite_twisted.1 isHyperfinite_twisted.2
    hG (StandardInvariantSanity.isomorphic_of_isStandardInvariant hG
      StandardInvariantSanity.isStandardInvariant_torusLattice)).2.2

/-- Strongly amenable inclusions of infinite depth exist: some inclusion of von Neumann algebras
is strongly amenable, of index `4`, and none of its standard invariants has finite depth. -/
theorem exists_isStronglyAmenable_not_hasFiniteDepth :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), IsStronglyAmenable N M ∧
        VonNeumannAlgebra.jonesIndex N M = 4 ∧
        ∀ (𝔄 : Type) (_ : Ring 𝔄) (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄) (_ : StarModule ℂ 𝔄)
          (G : LambdaLattice 𝔄),
          IsStandardInvariant N M G.toCommutingSquareLattice → ¬ G.HasFiniteDepth :=
  ⟨_, _, _, _, _, _, isStronglyAmenable_twisted.1, isStronglyAmenable_twisted.2,
    fun _ _ _ _ _ _ hG => (principalGraph_isomorphic_of_isStandardInvariant_twisted hG).1⟩

/-- The first relative commutant of the twisted diagonal inclusion is not a factor: in every
standard invariant of it, taken with its trace, the algebra `A 0 1` contains a projection other
than `0` and `1` that commutes with `A 0 1`. Ergodicity of the core is a property of the union
of the relative commutants, not of its members. -/
theorem exists_isStarProjection_mem_alg_zero_one_twisted {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄]
    [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {G : LambdaLattice 𝔄}
    (hG : IsStandardInvariant TwistedTower.twistedSmall TwistedTower.twistedLarge
      G.toCommutingSquareLattice) :
    ∃ p ∈ G.alg 0 1, IsStarProjection p ∧ p ≠ 0 ∧ p ≠ 1 ∧ ∀ x ∈ G.alg 0 1, p * x = x * p := by
  obtain ⟨φ, hφ, -, -⟩ := StandardInvariantSanity.isomorphic_of_isStandardInvariant hG
    StandardInvariantSanity.isStandardInvariant_torusLattice
  have hq : IsStarProjection (TensorTower.siteUnit (n := 2) 0 0 0) :=
    ⟨TensorTower.siteUnit_mul_siteUnit_same 0 0 0 0, TensorTower.star_siteUnit 0 0 0⟩
  have hqt : TensorTower.siteUnit (n := 2) 0 0 0 ∈ TensorTower.torus 0 1 := by
    rw [TensorTower.mem_torus]
    refine ⟨TensorTower.loc_mono (by simp) (TensorTower.siteUnit_mem_loc 0 0 0), ?_⟩
    have hch : TensorTower.charge 1 = TensorTower.siteUnit 0 1 1 := by simp [TensorTower.charge]
    rw [hch, TensorTower.siteUnit_mul_siteUnit_of_ne 0 (by decide),
      TensorTower.siteUnit_mul_siteUnit_of_ne 0 (by decide)]
  have hq1 : TensorTower.siteUnit (n := 2) 0 0 0 ≠ 1 := by
    intro h1
    have h2 : TensorTower.siteUnit (n := 2) 0 0 0 * TensorTower.siteUnit 0 1 1 = 0 :=
      TensorTower.siteUnit_mul_siteUnit_of_ne 0 (by decide) 0 1
    rw [h1, one_mul] at h2
    exact TensorTower.siteUnit_ne_zero 0 1 1 h2
  set q : TensorTower.torusTop :=
    ⟨TensorTower.siteUnit (n := 2) 0 0 0, TensorTower.torus_le_torusTop 0 1 hqt⟩ with hqdef
  have hqalg : q ∈ torusLattice.alg 0 1 := hqt
  refine ⟨φ.symm q, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hφ 0 1, φ.apply_symm_apply]
    exact hqalg
  · show φ.symm q * φ.symm q = φ.symm q
    rw [← map_mul]
    exact congrArg φ.symm (Subtype.ext hq.isIdempotentElem)
  · show star (φ.symm q) = φ.symm q
    rw [← map_star]
    exact congrArg φ.symm (Subtype.ext hq.isSelfAdjoint)
  · intro h0
    have h1 : q = 0 := by
      have := congrArg φ h0
      rwa [φ.apply_symm_apply, map_zero] at this
    exact TensorTower.siteUnit_ne_zero (n := 2) 0 0 0 (congrArg Subtype.val h1)
  · intro h0
    have h1 : q = 1 := by
      have := congrArg φ h0
      rwa [φ.apply_symm_apply, map_one] at this
    exact hq1 (congrArg Subtype.val h1)
  · intro x hx
    have hx' : ((φ x : TensorTower.torusTop) : TensorTower 2) ∈ TensorTower.torus 0 1 :=
      (hφ 0 1 x).1 hx
    have h1 : q * φ x = φ x * q :=
      Subtype.ext (TensorTower.mul_comm_of_mem_torus_zero_one hqt hx')
    have h2 : φ (φ.symm q * x) = φ (x * φ.symm q) := by
      rw [map_mul, map_mul, φ.apply_symm_apply]
      exact h1
    exact EquivLike.injective φ h2

/-- Strongly amenable inclusions whose first relative commutant is not a factor exist: some
inclusion of von Neumann algebras is strongly amenable, and in each of its standard invariants,
taken with its trace, the algebra `A 0 1` contains a projection other than `0` and `1` that
commutes with `A 0 1`. -/
theorem exists_isStronglyAmenable_isStarProjection_mem_alg_zero_one :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), IsStronglyAmenable N M ∧
        ∀ (𝔄 : Type) (_ : Ring 𝔄) (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄) (_ : StarModule ℂ 𝔄)
          (G : LambdaLattice 𝔄), IsStandardInvariant N M G.toCommutingSquareLattice →
          ∃ p ∈ G.alg 0 1, IsStarProjection p ∧ p ≠ 0 ∧ p ≠ 1 ∧
            ∀ x ∈ G.alg 0 1, p * x = x * p :=
  ⟨_, _, _, _, _, _, isStronglyAmenable_twisted.1,
    fun _ _ _ _ _ _ hG => exists_isStarProjection_mem_alg_zero_one_twisted hG⟩

/-- A strongly amenable inclusion of index `4` and infinite depth whose principal graph, read in
any Jones tower, has norm `2`, the square root of the index. -/
theorem exists_isStronglyAmenable_graphNorm_eq_two :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), IsStronglyAmenable N M ∧
        VonNeumannAlgebra.jonesIndex N M = 4 ∧
        ∀ (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
          (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)
          (hT : IsJonesTower N M T e tr), (principalGraphOfTower hT).graphNorm = 2 := by
  refine ⟨_, _, _, _, _, _, isStronglyAmenable_twisted.1, isStronglyAmenable_twisted.2, fun B _ _ _ _ T e tr hT => ?_⟩
  have h := ((isStronglyAmenable_iff_of_isJonesTower hT).1 isStronglyAmenable_twisted.1).2.2.1
  rw [isStronglyAmenable_twisted.2, show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num] at h
  exact (ENNReal.pow_right_strictMono two_ne_zero).injective h

/-- Strongly amenable inclusions exist in whose Jones towers the first relative commutant has a
central projection other than `0` and `1`. -/
theorem exists_isStronglyAmenable_central_projection :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), IsStronglyAmenable N M ∧
        ∀ (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
          (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ),
          IsJonesTower N M T e tr →
          ∃ p ∈ relativeCommutant (T 0) (T 1), IsStarProjection p ∧ p ≠ 0 ∧ p ≠ 1 ∧
            ∀ x ∈ relativeCommutant (T 0) (T 1), p * x = x * p := by
  refine ⟨_, _, _, _, _, _, isStronglyAmenable_twisted.1, fun B _ _ _ _ T e tr hT => ?_⟩
  have hG := StandardInvariantSanity.isStandardInvariant_torusLattice
  obtain ⟨p, hp, hpp, hp0, hp1, hpc⟩ := exists_isStarProjection_mem_alg_zero_one_twisted hG
  obtain ⟨-, B₁, _, _, _, _, T₁, e₁, tr₁, hT₁, φ, hφ, -, -, -⟩ := hG
  obtain ⟨Ψ, hΨ, -, -, -, -⟩ := hT₁.exists_starAlgEquiv_iSup_relativeCommutant hT
  let Φ := φ.trans Ψ
  have hmem : ∀ x, x ∈ torusLattice.alg 0 1 ↔ (Φ x : B) ∈ relativeCommutant (T 0) (T 1) :=
    fun x => (hφ 0 1 x).trans (hΨ 0 1 (φ x)).symm
  refine ⟨Φ p, (hmem p).1 hp, (hpp.map Φ.toStarAlgHom).map (StarSubalgebra.subtype _),
    fun h => hp0 (Φ.injective ?_), fun h => hp1 (Φ.injective ?_), fun x hx => ?_⟩
  · rw [map_zero]
    exact Subtype.ext h
  · rw [map_one]
    exact Subtype.ext h
  · have hxV := mem_iSup_relativeCommutant_zero hx
    have h2 := congrArg Φ (hpc _ ((hmem (Φ.symm ⟨x, hxV⟩)).2 (by
      rw [Φ.apply_symm_apply]
      exact hx)))
    rw [map_mul, map_mul, Φ.apply_symm_apply] at h2
    exact congrArg Subtype.val h2

/-- Strong amenability at infinite depth, with the half-line `A_∞` as principal graph. An
inclusion of hyperfinite algebras whose standard invariant is isomorphic to the Temperley-Lieb
lattice of modulus `2` is strongly amenable; its index is `4`, and its standard invariant has
infinite depth. -/
theorem isStronglyAmenable_of_isomorphic_temperleyLieb_two {N M : VonNeumannAlgebra H}
    (hN : N.IsHyperfiniteB) (hM : M.IsHyperfiniteB) {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄]
    [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {G : LambdaLattice 𝔄}
    (hG : IsStandardInvariant N M G.toCommutingSquareLattice)
    (hGT : G.Isomorphic (temperleyLieb 2)) :
    IsStronglyAmenable N M ∧ VonNeumannAlgebra.jonesIndex N M = 4 ∧ ¬ G.HasFiniteDepth := by
  refine ⟨of_lambdaLattice_isStronglyAmenable hG hN hM (
    (LambdaLattice.StronglyAmenableSanity.isStronglyAmenable_iff_of_isomorphic hGT).2
      LambdaLattice.StronglyAmenableSanity.isStronglyAmenable_temperleyLieb_two), ?_,
    fun hfin => ?_⟩
  · rw [StandardInvariantSanity.jonesIndex_eq hG, toCommutingSquareLattice_modulus,
      hGT.modulus_eq]
    have h2 : (temperleyLieb 2).modulus = 2 := Nat.cast_ofNat
    rw [h2]
    norm_num
  · obtain ⟨e, -, -⟩ :=
      LambdaLattice.StronglyAmenableSanity.principalGraph_isomorphic_of_isomorphic hGT
    have hfin' : Finite G.PrincipalVertex := hfin
    exact temperleyLieb_not_hasFiniteDepth 2 le_rfl (Finite.of_equiv _ e)

/-! ### Properties -/

/-- The two algebras of a strongly amenable subfactor are hyperfinite. -/
theorem isHyperfinite {N M : VonNeumannAlgebra H} (h : IsStronglyAmenable N M) :
    N.IsHyperfiniteB ∧ M.IsHyperfiniteB :=
  ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- A strongly amenable subfactor is an inclusion of factors of type II₁ of finite index. -/
theorem isIIOneFactor_and_index_ne_top {N M : VonNeumannAlgebra H}
    (h : IsStronglyAmenable N M) :
    N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧ VonNeumannAlgebra.jonesIndex N M ≠ ⊤ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- The notion is an invariant of the inclusion: if a star-isomorphism of `M` onto `Q` carries
`N` onto `P`, where `P ⊆ Q` are hyperfinite factors of type II₁ of finite index, and `N ⊆ M` is
a strongly amenable subfactor, then so is `P ⊆ Q`. -/
theorem of_conjugate {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}
    (hP : P.IsIIOneFactor) (hQ : Q.IsIIOneFactor) (hPf : P.IsHyperfiniteB) (hQf : Q.IsHyperfiniteB)
    (hPQ : P ≤ Q) (hidx : VonNeumannAlgebra.jonesIndex P Q ≠ ⊤)
    (θ : M.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra)
    (hθ : ∀ x : M.toStarSubalgebra, (θ x : K →L[ℂ] K) ∈ P ↔ (x : H →L[ℂ] H) ∈ N)
    (h : IsStronglyAmenable N M) : IsStronglyAmenable P Q := by
  obtain ⟨-, -, -, -, -, -, B, i₁, i₂, i₃, i₄, T, e, tr, hT, hg, he⟩ := h
  have hT' := hT.of_starAlgEquiv hP hQ hPQ hidx θ hθ
  rw [hT.jonesIndex_eq, ← hT'.jonesIndex_eq] at hg
  exact ⟨hP, hQ, hPQ, hidx, hPf, hQf, B, i₁, i₂, i₃, i₄, T, e, tr, hT', hg, he⟩

/-! ### Non-examples -/

/-- The von Neumann algebra of the group of all permutations of `ℕ`, a factor of type II₁ that is
not hyperfinite, is not a strongly amenable subfactor of itself. -/
theorem not_isStronglyAmenable_self_groupVN_perm_nat :
    ¬ IsStronglyAmenable (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ)))
      (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ))) :=
  fun h => GroupVonNeumann.not_isHyperfinite_groupVN_perm_nat (isHyperfinite h).1

/-- Hyperfiniteness is not read off the standard invariant: some factor of type II₁ has the
trivial λ-lattice as its standard invariant in itself, which is amenable with its trace extremal
on the union, and is not a strongly amenable subfactor of itself. -/
theorem exists_isStandardInvariant_trivial_and_not_isStronglyAmenable :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (M : VonNeumannAlgebra H), M.IsIIOneFactor ∧
        IsStandardInvariant M M LambdaLattice.trivial.toCommutingSquareLattice ∧
        LambdaLattice.trivial.IsAmenable ∧
        LambdaLattice.trivial.IsExtremalOn (LambdaLattice.trivial.core 0) ∧
        ¬ IsStronglyAmenable M M :=
  ⟨_, inferInstance, inferInstance, inferInstance,
    GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ)),
    GroupVonNeumann.isIIOneFactor_groupVN_perm_nat,
    StandardInvariantSanity.isStandardInvariant_trivial
      GroupVonNeumann.isIIOneFactor_groupVN_perm_nat,
    LambdaLattice.StronglyAmenableSanity.isStronglyAmenable_trivial.1,
    LambdaLattice.StronglyAmenableSanity.isStronglyAmenable_trivial.2.1,
    not_isStronglyAmenable_self_groupVN_perm_nat⟩

/-- Hyperfiniteness is not read off the tower: some inclusion of factors of type II₁ has a Jones
tower with amenable principal graph and extremal trace and is not strongly amenable. -/
theorem exists_isJonesTower_and_not_isStronglyAmenable :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B)
      (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)
      (hT : IsJonesTower N M T e tr),
      (principalGraphOfTower hT).graphNorm ^ 2 = VonNeumannAlgebra.jonesIndex N M ∧
        IsExtremalTraceOn tr (⨆ j, relativeCommutant (T 0) (T j)) ∧
        ¬ IsStronglyAmenable N M := by
  obtain ⟨H, i₁, i₂, i₃, M, hM, hG, ha, he, hn⟩ :=
    exists_isStandardInvariant_trivial_and_not_isStronglyAmenable
  obtain ⟨hN, -, hle, hidx⟩ := StandardInvariantSanity.isIIOneFactor_and_index_ne_top hG
  obtain ⟨B, j₁, j₂, j₃, j₄, T, e, tr, hT⟩ :=
    exists_isJonesTower_of_jonesIndex_ne_top hN hM hle hidx
  obtain ⟨h1, h2⟩ := (tower_conditions_iff_of_isStandardInvariant hG hT).2 ⟨ha, he⟩
  exact ⟨H, i₁, i₂, i₃, M, M, B, j₁, j₂, j₃, j₄, T, e, tr, hT, h1, h2, hn⟩

/-- An inclusion of infinite index is not a strongly amenable subfactor. -/
theorem not_isStronglyAmenable_of_jonesIndex_eq_top {N M : VonNeumannAlgebra H}
    (h : VonNeumannAlgebra.jonesIndex N M = ⊤) : ¬ IsStronglyAmenable N M :=
  fun hs => (isIIOneFactor_and_index_ne_top hs).2.2.2 h

/-- A concrete inclusion of factors of type II₁ of infinite index: the group von Neumann algebra
of the stabiliser of a point in that of the group of all permutations of an infinite set is not
a strongly amenable subfactor. -/
theorem not_isStronglyAmenable_groupVN_stabilizer {α : Type w} [Infinite α] (a : α) :
    ¬ IsStronglyAmenable
      (GroupVonNeumann.groupVN (MulAction.stabilizer (Equiv.Perm α) a))
      (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm α))) :=
  not_isStronglyAmenable_of_jonesIndex_eq_top
    (GroupVonNeumann.jonesIndex_groupVN_stabilizer a).2.2.2

/-- The algebra of all bounded operators is not a strongly amenable subfactor of itself: it is
not a factor of type II₁. -/
theorem not_isStronglyAmenable_allOperators :
    ¬ IsStronglyAmenable (VonNeumannAlgebra.allOperators H)
      (VonNeumannAlgebra.allOperators H) :=
  fun h => VonNeumannAlgebra.not_isIIOneFactor_allOperators (isIIOneFactor_and_index_ne_top h).1

/-- An inclusion with a standard invariant that is not amenable is not a strongly amenable
subfactor, whatever the union of its relative commutants. -/
theorem not_isStronglyAmenable_of_not_isAmenable {N M : VonNeumannAlgebra H}
    {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {G : LambdaLattice 𝔄}
    (hG : IsStandardInvariant N M G.toCommutingSquareLattice) (hGa : ¬ G.IsAmenable) :
    ¬ IsStronglyAmenable N M :=
  fun h => hGa (isAmenable_and_isExtremalOn_of_isStandardInvariant h hG).1

/-- An inclusion whose standard invariant is isomorphic to the Temperley-Lieb lattice of modulus
`3`, of index `9` with the half-line of squared norm `4` as principal graph, is not a strongly
amenable subfactor. -/
theorem not_isStronglyAmenable_of_isomorphic_temperleyLieb {N M : VonNeumannAlgebra H}
    {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {G : LambdaLattice 𝔄}
    (hG : IsStandardInvariant N M G.toCommutingSquareLattice)
    (hGT : G.Isomorphic (temperleyLieb 3)) : ¬ IsStronglyAmenable N M :=
  not_isStronglyAmenable_of_not_isAmenable hG fun h =>
    temperleyLieb_three_not_isAmenable
      ((LambdaLattice.StronglyAmenableSanity.isAmenable_iff_of_isomorphic hGT).1 h)

/-- An inclusion with a standard invariant on whose algebra the trace is not extremal, as
happens when that algebra has a central projection other than `0` and `1`, is not a strongly
amenable subfactor, even if the principal graph is amenable. -/
theorem not_isStronglyAmenable_of_central {N M : VonNeumannAlgebra H} {𝔄 : Type u}
    [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {G : LambdaLattice 𝔄}
    (hG : IsStandardInvariant N M G.toCommutingSquareLattice) {p : 𝔄} (hp : IsStarProjection p)
    (hc : ∀ x, p * x = x * p) (hp0 : p ≠ 0) (hp1 : p ≠ 1) : ¬ IsStronglyAmenable N M :=
  fun h => (eq_zero_or_eq_one_of_central h hG hp hc).elim hp0 hp1

/-! ### Values of the ingredients -/

/-- The choice of representatives in the principal graph is harmless: the number of edges
between the classes of any new minimal projections `p` of depth `k` and `q` of depth `k + 1` is
the dimension of `p * (N' ∩ T (k + 1)) * q`. -/
theorem adj_principalGraphOfTower_mk {N M : VonNeumannAlgebra H} {B : Type u} [Ring B]
    [StarRing B] [Algebra ℂ B] [StarModule ℂ B] {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B}
    {tr : B →ₗ[ℂ] ℂ} (hT : IsJonesTower N M T e tr) (k : ℕ)
    (p : {p : B // IsMinimalProjection (relativeCommutant (T 0) (T k)) p ∧
      p ∉ projectionIdeal (fun k => relativeCommutant (T 0) (T k)) e k})
    (q : {q : B // IsMinimalProjection (relativeCommutant (T 0) (T (k + 1))) q ∧
      q ∉ projectionIdeal (fun k => relativeCommutant (T 0) (T k)) e (k + 1)}) :
    (principalGraphOfTower hT).adj ⟨k, Quot.mk _ p⟩ ⟨k + 1, Quot.mk _ q⟩ =
      Module.finrank ℂ
        (projectionCorner (fun k => relativeCommutant (T 0) (T k)) (k + 1) p.1 q.1) := by
  show (if k + 1 = k + 1 then _ else _) = _
  rw [if_pos rfl]
  have hmono : Monotone fun k => relativeCommutant (T 0) (T k) :=
    monotone_nat_of_le_succ fun j _ hx =>
      Tower.mem_relativeCommutant_of_le le_rfl (hT.isAlgebraic.mono j) hx
  have hp := projectionEquiv_quot_out (fun k => relativeCommutant (T 0) (T k)) e k p
  have hq := projectionEquiv_quot_out (fun k => relativeCommutant (T 0) (T k)) e (k + 1) q
  refine finrank_projectionCorner_congr hmono (Nat.le_succ k) ?_ p.2.1.2.1.isIdempotentElem ?_
    q.2.1.2.1.isIdempotentElem hp hq
  · exact (Quot.out (Quot.mk _ p)).2.1.2.1.isIdempotentElem
  · exact (Quot.out (Quot.mk _ q)).2.1.2.1.isIdempotentElem

/-- The relative commutants begin their new part one step above `N`: at depth one no projection
is old, so every class of minimal projections of `N' ∩ M` is a vertex of the principal graph. -/
theorem projectionIdeal_one_eq_bot {N M : VonNeumannAlgebra H} {B : Type u} [Ring B] [StarRing B]
    [Algebra ℂ B] [StarModule ℂ B] {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
    (hT : IsJonesTower N M T e tr) :
    projectionIdeal (fun k => relativeCommutant (T 0) (T k)) e 1 = ⊥ := by
  rw [projectionIdeal, Submodule.span_eq_bot]
  rintro a ⟨x, -, y, -, rfl⟩
  simp [hT.isAlgebraic.e_zero]

/-- A strongly amenable subfactor has a Jones tower in which every minimal projection of `N' ∩ M`
is a vertex of the graph: the ideal of old projections of depth one is zero. -/
theorem exists_isJonesTower_projectionIdeal_one_eq_bot :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B)
      (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ),
      IsStronglyAmenable N M ∧ IsJonesTower N M T e tr ∧
        projectionIdeal (fun k => relativeCommutant (T 0) (T k)) e 1 = ⊥ := by
  obtain ⟨-, -, -, -, -, -, B, i₁, i₂, i₃, i₄, T, e, tr, hT, -⟩ := isStronglyAmenable_twisted.1
  exact ⟨_, _, _, _, _, _, B, i₁, i₂, i₃, i₄, T, e, tr, isStronglyAmenable_twisted.1, hT,
    projectionIdeal_one_eq_bot hT⟩

/-- In the `2 × 2` matrices the space between the matrix unit `e₀₀` and itself is the line through
it. -/
theorem projectionCorner_single_single :
    projectionCorner (fun _ => (⊤ : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ))) 0
        (Matrix.single 0 0 1) (Matrix.single 0 0 1) =
      Submodule.span ℂ {Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)} := by
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  · rintro _ ⟨a, -, rfl⟩
    refine Submodule.mem_span_singleton.2 ⟨a 0 0, ?_⟩
    show a 0 0 • Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) =
      Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) * (a * Matrix.single 0 0 1)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.single_apply]
  · exact ⟨1, show (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ (⊤ : StarSubalgebra ℂ _) from one_mem _,
      by simp⟩

/-- The mean of the two coordinates is not extremal among the traces on `ℂ²`: half a coordinate is
a smaller positive trace that is no multiple of it. -/
theorem not_isExtremalTraceOn_average :
    ¬ IsExtremalTraceOn
      ((1 / 2 : ℂ) • ((LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) + LinearMap.proj 1))
      (⊤ : StarSubalgebra ℂ (Fin 2 → ℂ)) := by
  intro h
  obtain ⟨c, hc⟩ := h
    (((1 / 2 : ℂ) • (LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ)).comp
      (⊤ : StarSubalgebra ℂ (Fin 2 → ℂ)).toSubalgebra.toSubmodule.subtype)
    (fun x y => congrArg (fun z : Fin 2 → ℂ => (1 / 2 : ℂ) • z 0)
      (mul_comm (x : Fin 2 → ℂ) y))
    fun x => ⟨Complex.normSq ((x : Fin 2 → ℂ) 0) / 2,
      ⟨div_nonneg (Complex.normSq_nonneg _) two_pos.le, by
        have := Complex.normSq_nonneg ((x : Fin 2 → ℂ) 1)
        simp [Complex.normSq_apply] at this ⊢
        linarith⟩,
      show (1 / 2 : ℂ) * ((starRingEnd ℂ) ((x : Fin 2 → ℂ) 0) * (x : Fin 2 → ℂ) 0) = _ by
        rw [← Complex.normSq_eq_conj_mul_self]
        push_cast
        ring⟩
  have h1 : (1 / 2 : ℂ) * 1 = c * ((1 / 2 : ℂ) * (1 + 1)) := hc 1
  have h2 : (1 / 2 : ℂ) * 0 = c * ((1 / 2 : ℂ) * (0 + 1)) :=
    hc ⟨![0, 1], StarSubalgebra.mem_top⟩
  have h3 : c = 0 := by simpa using h2.symm
  rw [h3, zero_mul] at h1
  norm_num at h1

/-! ### The model algebra -/

/-- **The model algebra is a factor.** Let `G` be a standard invariant of `N ⊆ M` with its
trace, and let `π`, `Ω` be a representation of the trace on a Hilbert space:
`⟪π a Ω, π b Ω⟫ = tr (a⋆ b)`, with the vectors `π a Ω` dense. Let `P` be the von Neumann algebra
generated by the images of the algebras `A 0 j`, the relative commutants `N' ∩ M_j`: the model
algebra `M^st` of the inclusion. Then `N ⊆ M` is a strongly amenable subfactor exactly when `N`
and `M` are hyperfinite, the standard invariant is amenable and `P` is a factor. -/
theorem isStronglyAmenable_iff_isFactor {N M : VonNeumannAlgebra H} {𝔄 : Type u}
    [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {G : LambdaLattice 𝔄}
    (hG : IsStandardInvariant N M G.toCommutingSquareLattice)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : 𝔄 →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K)
    (hπ : ∀ a b, ⟪π a Ω, π b Ω⟫_ℂ = G.tr (star a * b)) (hd : DenseRange fun a => π a Ω)
    {P : VonNeumannAlgebra K}
    (hP : IsLeast {Q : VonNeumannAlgebra K | ∀ j, ∀ x ∈ G.alg 0 j, π x ∈ Q} P) :
    IsStronglyAmenable N M ↔
      N.IsHyperfiniteB ∧ M.IsHyperfiniteB ∧ G.IsAmenable ∧ P.IsFactorB := by
  have hc : {Q : VonNeumannAlgebra K | ∀ j, ∀ x ∈ G.alg 0 j, π x ∈ Q} =
      {Q : VonNeumannAlgebra K | ∀ x ∈ G.core 0, π x ∈ Q} := by
    ext Q
    constructor
    · intro h x hx
      obtain ⟨j, hj⟩ := (LambdaLattice.StronglyAmenableSanity.mem_core_iff G 0 x).1 hx
      exact h j x hj
    · intro h j x hx
      exact h x ((LambdaLattice.StronglyAmenableSanity.mem_core_iff G 0 x).2 ⟨j, hx⟩)
  rw [hc] at hP
  rw [isStronglyAmenable_iff hG,
    ← G.isExtremalOn_iff_isFactor (G.core 0) π Ω hπ hd hP]

/-- **The second condition is the source's, in every Jones tower.** Let `π`, `Ω` be a
representation of the trace of any Jones tower on the union `U` of the relative commutants
`(T 0)' ∩ T j`: `⟪π a Ω, π b Ω⟫ = tr (a⋆ b)`, with the vectors `π a Ω` dense. No extremality of the
inclusion is assumed. The trace is extremal on `U` exactly when the von Neumann algebra generated
by `π U`, the model algebra `M^st`, is a factor. -/
theorem isExtremalTraceOn_iSup_iff_isFactor {N M : VonNeumannAlgebra H} {B : Type u} [Ring B]
    [StarRing B] [Algebra ℂ B] [StarModule ℂ B] {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B}
    {tr : B →ₗ[ℂ] ℂ} (hT : IsJonesTower N M T e tr)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B) →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K)
    (hπ : ∀ a b, ⟪π a Ω, π b Ω⟫_ℂ = tr (star a * b : B)) (hd : DenseRange fun a => π a Ω)
    {P : VonNeumannAlgebra K} (hP : IsLeast {Q : VonNeumannAlgebra K | ∀ a, π a ∈ Q} P) :
    IsExtremalTraceOn tr (⨆ j, relativeCommutant (T 0) (T j)) ↔ P.IsFactorB := by
  have h := hT.isAlgebraic
  have hcomm : ∀ x y : (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B),
      tr (x * y : B) = tr (y * x : B) := by
    intro x y
    obtain ⟨i, hi⟩ := (Tower.mem_iSup_relativeCommutant_iff h).1 x.2
    obtain ⟨j, hj⟩ := (Tower.mem_iSup_relativeCommutant_iff h).1 y.2
    exact h.tr_mul_comm (max i j)
      _ (h.mono_le (le_max_left i j) (Tower.mem_relativeCommutant_iff.1 hi).1)
      _ (h.mono_le (le_max_right i j) (Tower.mem_relativeCommutant_iff.1 hj).1)
  have hΩf : ∀ a, ⟪Ω, π a Ω⟫_ℂ = tr (a : B) := by
    intro a
    have h1 := hπ 1 a
    rwa [map_one, one_apply_eq_self, star_one, OneMemClass.coe_one, one_mul] at h1
  have hΩ : ‖Ω‖ = 1 := by
    have h1 := hΩf 1
    rw [map_one, one_apply_eq_self, OneMemClass.coe_one, h.tr_one] at h1
    have h2 : ‖Ω‖ ^ 2 = 1 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h1]
      simp
    nlinarith [norm_nonneg Ω]
  have htr : ∀ x y, ⟪Ω, π (x * y) Ω⟫_ℂ = ⟪Ω, π (y * x) Ω⟫_ℂ := fun x y => by
    rw [hΩf, hΩf]
    exact hcomm x y
  have hsep : ∀ m ∈ VonNeumannAlgebra.bicommutant π.range, m Ω = 0 → m = 0 := fun m hm hm0 => by
    refine VonNeumannAlgebra.eq_zero_of_apply_eq_zero (fun ξ => ?_) ?_ hm hm0
    · refine closure_mono ?_ (hd ξ)
      rintro _ ⟨a, rfl⟩
      exact ⟨π a, ⟨a, rfl⟩, rfl⟩
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      have h1 := htr x y
      rwa [map_mul, map_mul] at h1
  have hPeq : P = VonNeumannAlgebra.bicommutant π.range := by
    refine le_antisymm (hP.2 fun a => VonNeumannAlgebra.mem_bicommutant_of_mem ⟨a, rfl⟩)
      (VonNeumannAlgebra.bicommutant_le ?_)
    rintro _ ⟨a, rfl⟩
    exact hP.1 a
  rw [hPeq, VonNeumannAlgebra.isFactor_bicommutant_iff_forall_tracial π hΩ htr hsep]
  simp only [hΩf]
  rfl

/-- **A strongly amenable subfactor has a model algebra, and it is a factor.** Every standard
invariant `G` of a strongly amenable subfactor, taken with its trace, has a representation `π`,
`Ω` of the trace, with `⟪π a Ω, π b Ω⟫ = tr (a⋆ b)` and the vectors `π a Ω` dense, in which the
images of the algebras `A 0 j` generate a von Neumann algebra `P`; it is a factor. -/
theorem exists_representation_isFactor {N M : VonNeumannAlgebra H}
    (h : IsStronglyAmenable N M) {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {G : LambdaLattice 𝔄}
    (hG : IsStandardInvariant N M G.toCommutingSquareLattice) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (π : 𝔄 →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K) (P : VonNeumannAlgebra K),
      (∀ a b, ⟪π a Ω, π b Ω⟫_ℂ = G.tr (star a * b)) ∧ DenseRange (fun a => π a Ω) ∧
        IsLeast {Q : VonNeumannAlgebra K | ∀ j, ∀ x ∈ G.alg 0 j, π x ∈ Q} P ∧ P.IsFactorB := by
  obtain ⟨K, i₁, i₂, i₃, π, Ω, hπ, hd⟩ := G.exists_gns
  have key : IsLeast {Q : VonNeumannAlgebra K | ∀ j, ∀ x ∈ G.alg 0 j, π x ∈ Q}
      (VonNeumannAlgebra.bicommutant ((G.core 0).map π)) := by
    refine ⟨fun j x hx => VonNeumannAlgebra.mem_bicommutant_of_mem
      (StarSubalgebra.mem_map.2 ⟨x, (LambdaLattice.StronglyAmenableSanity.mem_core_iff G 0 x).2
        ⟨j, hx⟩, rfl⟩), fun Q hQ => VonNeumannAlgebra.bicommutant_le fun a ha => ?_⟩
    obtain ⟨x, hx, rfl⟩ := StarSubalgebra.mem_map.1 ha
    obtain ⟨j, hj⟩ := (LambdaLattice.StronglyAmenableSanity.mem_core_iff G 0 x).1 hx
    exact hQ j x hj
  exact ⟨K, i₁, i₂, i₃, π, Ω, _, hπ, hd, key,
    ((isStronglyAmenable_iff_isFactor hG π Ω hπ hd key).1 h).2.2.2⟩

/-- **The model algebra of the twisted diagonal inclusion is a factor.** The inclusion
`{diag (x, θ x)} ⊆ M_2(L(S_∞))`, of index `4` and of infinite depth, is a strongly amenable
subfactor, and in a representation `π`, `Ω` of the trace of a standard invariant of it, the
images of the algebras `A 0 j` generate a factor. -/
theorem isStronglyAmenable_twisted_and_isFactor {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄]
    [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {G : LambdaLattice 𝔄}
    (hG : IsStandardInvariant TwistedTower.twistedSmall TwistedTower.twistedLarge
      G.toCommutingSquareLattice)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : 𝔄 →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K)
    (hπ : ∀ a b, ⟪π a Ω, π b Ω⟫_ℂ = G.tr (star a * b)) (hd : DenseRange fun a => π a Ω)
    {P : VonNeumannAlgebra K}
    (hP : IsLeast {Q : VonNeumannAlgebra K | ∀ j, ∀ x ∈ G.alg 0 j, π x ∈ Q} P) :
    IsStronglyAmenable TwistedTower.twistedSmall TwistedTower.twistedLarge ∧
      P.IsFactorB :=
  ⟨isStronglyAmenable_twisted.1,
    ((isStronglyAmenable_iff_isFactor hG π Ω hπ hd hP).1
      isStronglyAmenable_twisted.1).2.2.2⟩

/-! ### Standard invariants on algebras of the lowest universe -/

/-- Every inclusion of factors of type II₁ of finite index has a standard invariant on an algebra
of the lowest universe, so a condition on all such invariants of two inclusions is never empty:
it holds exactly when some invariant of the first is isomorphic to some invariant of the
second. -/
theorem exists_isStandardInvariant_type_and_forall_isomorphic_iff {K : Type u}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K} (hN : N.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hNM : N ≤ M) (hNMfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤)
    (hP : P.IsIIOneFactor) (hQ : Q.IsIIOneFactor) (hPQ : P ≤ Q)
    (hPQfin : VonNeumannAlgebra.jonesIndex P Q ≠ ⊤) :
    (∃ (𝔄 : Type) (_ : Ring 𝔄) (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄) (_ : StarModule ℂ 𝔄)
      (G : CommutingSquareLattice 𝔄), IsStandardInvariant N M G) ∧
    ((∀ (𝔄 𝔅 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
        [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
        (G₁ : CommutingSquareLattice 𝔄) (G₂ : CommutingSquareLattice 𝔅),
        IsStandardInvariant N M G₁ → IsStandardInvariant P Q G₂ → G₁.Isomorphic G₂) ↔
      ∃ (𝔄 𝔅 : Type) (_ : Ring 𝔄) (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄) (_ : StarModule ℂ 𝔄)
        (_ : Ring 𝔅) (_ : StarRing 𝔅) (_ : Algebra ℂ 𝔅) (_ : StarModule ℂ 𝔅)
        (G₁ : CommutingSquareLattice 𝔄) (G₂ : CommutingSquareLattice 𝔅),
        IsStandardInvariant N M G₁ ∧ IsStandardInvariant P Q G₂ ∧ G₁.Isomorphic G₂) := by
  obtain ⟨𝔄₀, _, _, _, _, G₀, hG₀, -⟩ :=
    StandardInvariantSanity.exists_isStandardInvariant hN hM hNM hNMfin
  obtain ⟨𝔅₀, _, _, _, _, H₀, hH₀, -⟩ :=
    StandardInvariantSanity.exists_isStandardInvariant hP hQ hPQ hPQfin
  obtain ⟨𝔄, i1, i2, i3, i4, G, hG, -⟩ :=
    StandardInvariantSanity.exists_isStandardInvariant_type hG₀
  obtain ⟨𝔅, j1, j2, j3, j4, G', hG', -⟩ :=
    StandardInvariantSanity.exists_isStandardInvariant_type hH₀
  refine ⟨⟨𝔄, i1, i2, i3, i4, G, hG⟩, fun h => ⟨𝔄, 𝔅, i1, i2, i3, i4, j1, j2, j3, j4,
    G, G', hG, hG', h 𝔄 𝔅 G G' hG hG'⟩, ?_⟩
  rintro ⟨𝔄₁, 𝔅₁, _, _, _, _, _, _, _, _, L, L', hL, hL', hLL'⟩ 𝔄₂ 𝔅₂ _ _ _ _ _ _ _ _ L₂ L₂'
    h₂ h₂'
  exact ((StandardInvariantSanity.isomorphic h₂ hL).trans hLL').trans
    (StandardInvariantSanity.isomorphic hL' h₂')

end StronglyAmenableSanity

end Subfactor
