import Canon.Lemmas.FareySet.AdjacencyMutation
import Canon.Lemmas.FareySet.FlipInnerEdge
import Canon.Lemmas.Published5.SchwartzAction.Maximal
import Canon.Lemmas.QuantumTeichmuller.Projective.Existence
import Canon.Lemmas.QuantumTeichmuller.Projective.MappingClasses
import Canon.Lemmas.QuantumTeichmuller.Projective.Representation
import Canon.QuantumTeichmuller.MappingClassOperator.Statements

/-!
# Proof of the projective representations of mapping class groups
-/

noncomputable section

open scoped Manifold ContDiff Topology
open FareySet FareySet.IdealTriangulation Filter QuantumTeichmuller
open LinearIsometryEquiv (phases mk_eq_mk_iff)

universe v u

namespace QuantumTeichmuller

variable {S Sbar : Type u} [TopologicalSpace S] [TopologicalSpace Sbar] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℝ, ℂ) ∞ S]

/-- **Quantum Teichmüller theory gives projective unitary representations of mapping class
groups.**

Route: that of Fock and Goncharov in outline. A representation with given central character
exists and is unique up to unitaries, by the Stone–von Neumann theorem
(`QuantumTeichmuller.exists_isCharacterSystem`,
`QuantumTeichmuller.IsCharacterSystem.exists_intertwines`). A flip acts by the quantum dilogarithm
and the intertwiner of its monomial part (`FareySet.IdealTriangulation.exists_monomialIntertwiner`).
Up to phases, a flip and its inverse compose to the identity (`QuantumTeichmuller.xInvolution`), and
the flips around a rectangle or a pentagon to a relabelling (`QuantumTeichmuller.xGon`). These
generate all relations of flips (`FareySet.IdealTriangulation.flipRelations_of_gons`,
`FareySet.IdealTriangulation.existsUnique_holonomy`), so there are operators up to phases between
any two triangulations; they commute with the symmetries because intertwiners are unique
(`FareySet.IdealTriangulation.exists_symmetryOperators`). The surface has a triangulation by
`Surface.IsPuncturedSurface.exists_isNondegenerate_inducesOrientation`; the rank and the kernel of
its form are in `FareySet.IdealTriangulation.rank_adjacency_add_card` and
`FareySet.IdealTriangulation.sum_adjacency_mul_eq_zero_iff_exists_cuspEndCount`. Functions on the
quantum moduli space act on the vectors with an entire orbit
(`Published5.SchwartzAction.exists_isDoubleAction`), and the operators of flips intertwine these
actions as forms (`Published5.SchwartzAction.IsDoubleAction.inner_eq`), by the difference equation
of the quantum dilogarithm. On the span of the images of these vectors under flips this is an action
(`Published5.SchwartzAction.exists_isInvariantDomain`). By Zorn's lemma its domain can be enlarged
to maximal ones that flips and mapping classes preserve, the Schwartz spaces
(`Published5.SchwartzAction.nonempty_moduliRepresentation`), and there too they intertwine the
actions (`Published5.SchwartzAction.IsInvariantDomain.apply_flip`,
`Published5.SchwartzAction.IsInvariantDomain.exists_apply_transport`).

Departures: each representation of given central character is treated by itself; the source starts
from that of the quantum double and decomposes it (Section 5.6). The relations come from identities
of operators and Schur's lemma, not from configurations of flags and the action on Schwartz spaces
(Theorems 5.4 and 6.1). The operators are built on all triangulations, self-folded ones included,
with the characters transported along flips
(`FareySet.IdealTriangulation.exists_centralCharacter`), so that the connectivity and relations of
the full flip graph apply; only non-degenerate triangulations enter the representation
(`FareySet.IdealTriangulation.exists_reflTransGen_isFlip_nondegenerate`). The difference equation
gives the intertwining of functions for small `ħ` only; for the others it follows by analytic
continuation in `ħ` (`Published5.SchwartzAction.IsGlued.inner_eq`). -/
theorem mappingClassGroup_projective_unitary_representation_proved {j : S → Sbar} {g n : ℕ}
    (hS : Surface.IsPuncturedSurface j g n) (hn : 1 ≤ n) (hgn : 2 < 2 * g + n)
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) S) {ħ : ℝ} (hħ : 0 < ħ)
    (lam : {P : Sbar // P ∉ Set.range j} → ℝ) :
    (∃ (G C : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C) (E : Type)
      (_ : TopologicalSpace E) (_ : MulAction G E) (_ : SimplyConnectedSpace E) (π : E → S)
      (cusp : C → Filter E) (ι : Type) (_ : Fintype ι)
      (T : FareySet.IdealTriangulation G π cusp ι),
      T.IsNondegenerate ∧ InducesOrientation o π cusp) ∧
    (∀ x : ℝ, ‖Complex.fockGoncharovPhiLine ħ x‖ = 1) ∧
    ((∀ P Q, lam P = lam Q) → Published5.cuspFunctionStabilizer hS o lam = ⊤) ∧
    ∀ {G : Type*} {C : Type*} [Group G] [CircularOrder C] [MulAction G C] {E : Type*}
      [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] {π : E → S}
      {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {χ : C → ℝ},
      InducesOrientation o π cusp → (∀ c (P : {P : Sbar // P ∉ Set.range j}),
        Tendsto (fun e => j (π e)) (cusp c) (𝓝 P.1) → χ c = lam P) →
      (∀ T : FareySet.IdealTriangulation G π cusp ι, T.IsNondegenerate →
        Fintype.card ι = 6 * g + 3 * n - 6 ∧ (∀ k, ∃! T', T.IsFlip T' k) ∧
          (∀ T' k, T.IsFlip T' k → T'.IsNondegenerate →
            Matrix.of T'.adjacency = Cluster.matrixMutation id (Matrix.of T.adjacency) k) ∧
          (∀ U : FareySet.IdealTriangulation G π cusp ι,
            U.IsNondegenerate → ∃ σ : Equiv.Perm ι,
              Relation.ReflTransGen (fun A B => (∃ k, A.IsFlip B k) ∧ B.IsNondegenerate) T
                (U.reindex σ)) ∧
          (∀ Φ : orderNormalizer G C, (T.map Φ).IsNondegenerate) ∧
          ((Matrix.of T.adjacency).map fun a : ℤ => (a : ℝ)).rank = 6 * g + 2 * n - 6 ∧
          LinearMap.ker ((Matrix.of T.adjacency).map fun a : ℤ => (a : ℝ)).toLin' =
            Submodule.span ℝ (Set.range fun c : C => fun e => (T.cuspEndCount c e : ℝ))) ∧
      (∀ T : FareySet.IdealTriangulation G π cusp ι, T.IsNondegenerate →
        ∃ W₀ : (ι → ℝ) →
            Schrodinger.L2 (Fin (3 * g + n - 3)) →L[ℂ] Schrodinger.L2 (Fin (3 * g + n - 3)),
          T.IsHeisenbergRepresentation ħ χ W₀ ∧
            ∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
              (W : (ι → ℝ) → H →L[ℂ] H),
              T.IsHeisenbergRepresentation ħ χ W →
                ∃ U : H ≃ₗᵢ[ℂ] Schrodinger.L2 (Fin (3 * g + n - 3)),
                  ∀ u x, U (W u x) = W₀ u (U x)) ∧
      ∀ (V : NondegenerateTriangulation G π cusp ι → Type v)
        [∀ T, NormedAddCommGroup (V T)] [∀ T, InnerProductSpace ℂ (V T)] [∀ T, CompleteSpace (V T)]
        (W : ∀ T, (ι → ℝ) → V T →L[ℂ] V T)
        (hW : ∀ T : NondegenerateTriangulation G π cusp ι,
          T.1.IsHeisenbergRepresentation ħ χ (W T)),
        (∀ T k, ∃ hU : UnitaryGroup fun t : ℝ => W T (t • Pi.single k 1),
          hU.functionalCalculus (Complex.fockGoncharovPhiLine ħ) ∈ unitary (V T →L[ℂ] V T)) ∧
        (∀ T T' k, T.1.IsFlip T'.1 k → ∃ K : V T' ≃ₗᵢ[ℂ] V T,
          T.1.IsMonomialIntertwiner k (W T) (W T') K ∧
            ∀ K₂ : V T' ≃ₗᵢ[ℂ] V T, T.1.IsMonomialIntertwiner k (W T) (W T') K₂ →
              ∃ z : Circle, ∀ x, K₂ x = (z : ℂ) • K x) ∧
        (∀ T T' (σ : Equiv.Perm ι) (Φ : orderNormalizer G C),
          (∀ c, χ ((Φ : Equiv.Perm C) c) = χ c) → T'.1 = (T.1.map Φ).reindex σ →
            ∃ J : V T ≃ₗᵢ[ℂ] V T',
              (∀ i (t : ℝ) x,
                J (W T (t • Pi.single (σ i) 1) x) = W T' (t • Pi.single i 1) (J x)) ∧
              ∀ J₂ : V T ≃ₗᵢ[ℂ] V T', (∀ i (t : ℝ) x,
                J₂ (W T (t • Pi.single (σ i) 1) x) = W T' (t • Pi.single i 1) (J₂ x)) →
                  ∃ z : Circle, ∀ x, J₂ x = (z : ℂ) • J x) ∧
        Nonempty (Published5.ModuliRepresentation hW) ∧
        ∀ T, ∃ ρ : Published5.cuspFunctionStabilizer hS o lam → unitary (V T →L[ℂ] V T),
          Representation.IsProjectiveUnitary ρ ∧
            ∀ (x : Published5.cuspFunctionStabilizer hS o lam)
              (ψ : Surface.diffeoGroup o (∅ : Set S)),
              (QuotientGroup.mk ψ : Surface.Mod o ∅) = x →
                (∃ u, IsMappingClassIntertwiner hW T (ψ : S ≃ₜ S) u) ∧
                  ∀ u, IsMappingClassIntertwiner hW T (ψ : S ≃ₜ S) u →
                    ∃ z : Circle, (ρ x : V T →L[ℂ] V T) = (z : ℂ) • u := by
  have : T2Space Sbar := hS.1.t2Space
  have : T2Space S := hS.2.1.isEmbedding.t2Space
  refine ⟨?_, norm_fockGoncharovPhiLine hħ, Published5.cuspFunctionStabilizer_eq_top hS, ?_⟩
  · have : IsManifold 𝓘(ℝ, ℂ) 1 S := IsManifold.of_le (n := ∞) (by simp)
    obtain ⟨G', C', _, _, _, E', _, _, _, π', cusp', ι', _, _, T, hT, hT'⟩ :=
      hS.exists_isNondegenerate_inducesOrientation hn hgn o
    exact ⟨G', C', ‹_›, ‹_›, ‹_›, E', ‹_›, ‹_›, ‹_›, π', cusp', ι', ‹_›, T, hT, hT'⟩
  intro G C _ _ _ E _ _ _ π cusp ι _ _ χ ho hχ
  -- the facts about a triangulation
  have hinner : ∀ (T : FareySet.IdealTriangulation G π cusp ι) i, T.IsInnerEdge i :=
    fun T i => T.isInnerEdge_of_isOfType hS.isOfType i
  have hinv : ∀ (_T : FareySet.IdealTriangulation G π cusp ι) (a : G) (c : C), χ (a • c) = χ c :=
    fun T => T.smul_eq_of_tendsto hS hχ
  have hcard : ∀ _T : FareySet.IdealTriangulation G π cusp ι,
      Fintype.card ι + 6 = 6 * g + 3 * n := fun T => by
    rw [← Nat.card_eq_fintype_card]
    exact T.card_edges_add_six_of_isOfType hS.isOfType
  refine ⟨fun T hT => ?_, fun T hT => ?_, fun V _ _ _ W hW => ?_⟩
  · have := T.isFareyAction
    obtain ⟨c, hc⟩ := T.exists_puncture_representatives hS
    refine ⟨by have := hcard T; omega, fun k => ?_, fun T' k hf hT' =>
        hf.adjacency_eq_matrixMutation (isNondegenerate_iff.1 hT) (isNondegenerate_iff.1 hT'),
      fun U hU => ?_, fun Φ => hT.smul Φ, ?_, ?_⟩
    · obtain ⟨T', hT'⟩ := T.exists_isFlip_of_isInnerEdge (hinner T k)
        (isNondegenerate_iff.1 hT k)
      exact ⟨T', hT', fun U hU => hU.unique hT'⟩
    · obtain ⟨σ, hσ⟩ := exists_reflTransGen_isFlip_nondegenerate T U (hinner T)
        (isNondegenerate_iff.1 hT) (isNondegenerate_iff.1 hU)
      exact ⟨σ, Relation.ReflTransGen.mono (fun A B h => ⟨h.1, isNondegenerate_iff.2 h.2.2⟩)
        _ _ hσ⟩
    · have h := rank_adjacency_add_card (T := T) (K := ℝ) (hinner T) hc
      rw [Fintype.card_fin] at h
      have := hcard T
      change (Matrix.of fun i k => (T.adjacency i k : ℝ)).rank = _
      omega
    · refine Submodule.ext fun w => ?_
      have hspan : (Set.range fun d : C => fun e => (T.cuspEndCount d e : ℝ)) =
          Set.range fun j => fun e => (T.cuspEndCount (c j) e : ℝ) := by
        refine Set.Subset.antisymm ?_ (Set.range_subset_iff.2 fun j => ⟨c j, rfl⟩)
        rintro _ ⟨d, rfl⟩
        obtain ⟨j, ⟨a, rfl⟩, -⟩ := hc d
        exact ⟨j, by simp [T.cuspEndCount_smul]⟩
      rw [hspan, LinearMap.mem_ker, Submodule.mem_span_range_iff_exists_fun]
      simp only [Matrix.toLin'_apply, funext_iff, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Matrix.of_apply, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [sum_adjacency_mul_eq_zero_iff_exists_cuspEndCount (hinner T) hc]
      simp only [eq_comm]
  · have := T.isFareyAction
    obtain ⟨c, hc⟩ := T.exists_puncture_representatives hS
    have : Nonempty C := ⟨c ⟨0, hn⟩⟩
    obtain ⟨θ, -, -, hθN, -⟩ := exists_centralCharacter hT (hinner T) hc χ (hinv T)
    obtain ⟨W₀, hW₀⟩ := exists_isCharacterSystem T.signedAdjacency_apply_eq_neg (θ T) hħ.ne'
      (N := 3 * g + n - 3) (by
        rw [finrank_formRadical hT (hinner T) hc, Fintype.card_fin]
        have := hcard T
        omega)
    refine ⟨W₀, hW₀.isHeisenbergRepresentation hT (hθN T hT), ?_⟩
    intro H _ _ _ W hW
    exact hW₀.exists_intertwines hħ.ne'
      (hW.isCharacterSystem hT (hθN T hT)) (L := LinearMap.id)
      Function.surjective_id (fun _ _ => rfl) fun _ _ => rfl
  -- the data of the triangulations
  have hdata : ∀ T₀ : NondegenerateTriangulation G π cusp ι,
      ∃ (θ : FareySet.IdealTriangulation G π cusp ι → (ι → ℝ) →ₗ[ℝ] ℝ)
        (W₀ : FareySet.IdealTriangulation G π cusp ι → (ι → ℝ) →
          Schrodinger.L2 (Fin (3 * g + n - 3)) →L[ℂ] Schrodinger.L2 (Fin (3 * g + n - 3))),
        (∀ T, IsCharacterSystem ħ T.signedAdjacency (θ T) (W₀ T)) ∧
        (∀ T : NondegenerateTriangulation G π cusp ι,
          IsCharacterSystem ħ T.1.signedAdjacency (θ T.1) (W T)) ∧
        (∀ T T' i, T.IsFlip T' i → ∀ r ∈ formRadical T'.signedAdjacency,
          θ T' r = θ T (monomialMap T.signedAdjacency i r)) ∧
        (∀ T (α : Equiv.Perm ι), ∀ r ∈ formRadical T.signedAdjacency,
          θ (T.reindex α) (r ∘ α) = θ T r) ∧
        ∀ φ : orderNormalizer G C, (∀ d, χ ((φ : Equiv.Perm C) d) = χ d) →
          ∀ T, ∀ r ∈ formRadical T.signedAdjacency, θ (φ • T) r = θ T r := by
    intro T₀
    have := T₀.1.isFareyAction
    obtain ⟨c, hc⟩ := T₀.1.exists_puncture_representatives hS
    have : Nonempty C := ⟨c ⟨0, hn⟩⟩
    obtain ⟨θ, hθ, hθ', hθN, hφ⟩ := exists_centralCharacter T₀.2 (hinner T₀.1) hc χ (hinv T₀.1)
    choose W₀ hW₀ using fun T : FareySet.IdealTriangulation G π cusp ι =>
      exists_isCharacterSystem T.signedAdjacency_apply_eq_neg (θ T) hħ.ne'
        (N := 3 * g + n - 3) (by
          rw [finrank_formRadical T₀.2 (hinner T₀.1) hc, Fintype.card_fin]
          have := hcard T
          omega)
    exact ⟨θ, W₀, hW₀, fun T =>
      (hW T).isCharacterSystem T.2 (hθN T.1 T.2), hθ, hθ', hφ⟩
  refine ⟨fun T k => ⟨(hW T).unitaryGroup k, by
      rw [UnitaryGroup.functionalCalculus_eq_calculus]
      exact UnitaryGroup.calculus_mem_unitary _ (norm_fockGoncharovPhiLine hħ)⟩,
    fun T T' k hf => ?_, fun T T' σ Φ hΦ hT' => ?_,
    Published5.SchwartzAction.nonempty_moduliRepresentation hħ hinner hW, fun T => ?_⟩
  · obtain ⟨θ, W₀, -, hWθ, hθ, -, -⟩ := hdata T
    exact exists_monomialIntertwiner hħ hWθ hθ hf
  · obtain ⟨θ, W₀, -, hWθ, -, hθ', hφ⟩ := hdata T
    exact exists_transport hħ hWθ hθ' (hφ Φ hΦ) hT'
  have := T.1.isFareyAction
  obtain ⟨θ, W₀, hW₀, hWθ, hθ, hθ', hφ⟩ := hdata T
  have hΓ := fun x => T.1.mem_cuspFunctionStabilizer hS ho hχ (x := x)
  obtain ⟨P, hmul, heq, hval⟩ :=
    exists_symmetryOperators hħ hW hWθ hW₀ hθ hθ' hφ hinner T
  choose Φ hΦ using fun x : Published5.cuspFunctionStabilizer hS o lam =>
    FareySet.IdealTriangulation.exists_isSymmetryOver T.1 ho
      (φ := ((Quotient.out (x : Surface.Mod o (∅ : Set S)) : Surface.diffeoGroup o (∅ : Set S)) :
        S ≃ₜ S)) (Quotient.out (x : Surface.Mod o (∅ : Set S))).2.1.1.2.2
  have hrep : ∀ x : Published5.cuspFunctionStabilizer hS o lam,
      (QuotientGroup.mk (Quotient.out (x : Surface.Mod o (∅ : Set S))) : Surface.Mod o ∅) = x :=
    fun x => QuotientGroup.out_eq' _
  have hlamΦ : ∀ (x : Published5.cuspFunctionStabilizer hS o lam) d,
      χ ((Φ x : Equiv.Perm C) d) = χ d := fun x d =>
    (hΓ x).1 x.2 _ _ (hrep x) (hΦ x) d
  refine ⟨fun x => Unitary.linearIsometryEquiv.symm (P (Φ x)), fun x y => ?_,
    fun x ψ hψ => ⟨?_, ?_⟩⟩
  · obtain ⟨a, ha⟩ := T.1.exists_smul_of_mk_eq
      (ψ := Quotient.out (x : Surface.Mod o (∅ : Set S)) *
        Quotient.out (y : Surface.Mod o (∅ : Set S)))
      (ψ' := Quotient.out ((x * y : Published5.cuspFunctionStabilizer hS o lam) :
        Surface.Mod o (∅ : Set S)))
      (Φ := ((Φ x * Φ y : orderNormalizer G C) : Equiv.Perm C))
      (by rw [QuotientGroup.mk_mul, hrep, hrep, hrep]; rfl) ((hΦ x).mul (hΦ y)) (hΦ (x * y))
    obtain ⟨z, hz⟩ := hmul (Φ x) (Φ y) (hlamΦ x) (hlamΦ y)
    obtain ⟨w, hw⟩ := heq (Φ x * Φ y) (Φ (x * y)) (fun d => (hlamΦ x _).trans (hlamΦ y d))
      (hlamΦ _) fun A => (smul_eq_smul_of_forall A ha).symm
    refine ⟨z * w, ContinuousLinearMap.ext fun v => ?_⟩
    show P (Φ x) (P (Φ y) v) = ((z * w : Circle) : ℂ) • P (Φ (x * y)) v
    rw [hz, hw, smul_smul, Circle.coe_mul]
  · obtain ⟨Ψ, hΨ⟩ := FareySet.IdealTriangulation.exists_isSymmetryOver T.1 ho
      (φ := (ψ : S ≃ₜ S)) ψ.2.1.1.2.2
    obtain ⟨T', σ, J, R, w, hT', hR, hJ⟩ := (hval Ψ ((hΓ x).1 x.2 ψ Ψ hψ hΨ)).1
    exact ⟨_, T', σ, Ψ, J, R, w, hΨ, hT', hR, hJ, rfl⟩
  · rintro u ⟨T', σ, Ψ, J, R, l, hΨ, hT', hR, hJ, rfl⟩
    have hlamΨ := (hΓ x).1 x.2 ψ Ψ hψ hΨ
    obtain ⟨a, ha⟩ := T.1.exists_smul_of_mk_eq (ψ := ψ)
      (ψ' := Quotient.out (x : Surface.Mod o (∅ : Set S))) (by rw [hψ, hrep]) hΨ (hΦ x)
    obtain ⟨w, hw⟩ := heq (Φ x) Ψ (hlamΦ x) hlamΨ fun A => smul_eq_smul_of_forall A ha
    obtain ⟨z, hz⟩ := (hval Ψ hlamΨ).2 T' σ J R l hT' hR hJ
    refine ⟨w * z, ContinuousLinearMap.ext fun v => ?_⟩
    show P (Φ x) v = ((w * z : Circle) : ℂ) • R (J v)
    rw [hw, hz, smul_smul, Circle.coe_mul]

end QuantumTeichmuller
