/-
The colimit of the cables does not depend on the lasagna algebra.
-/
import Canon.Bridge.Proofs.Lasagna.CableBraid.Assembly.Factorisation
import Canon.Lasagna.KhovanovTheory.Proofs.Existence
import Canon.Lemmas.StatementNotions.CabledColimit.Quotient
import Canon.Lemmas.StatementNotions.StrandPermutation.Basic
import Canon.StatementNotions.CabledColimit.Proofs.Comparison
import Canon.StatementNotions.CabledColimit.Proofs.Shells

/-!
# The colimit of the cables does not depend on the lasagna algebra

The `gl₂` Khovanov–Rozansky homology in the colimit is any lasagna algebra of the homology of `gl₂`
foams.  Two such algebras have isomorphic spaces on the cables of a framed link.  The isomorphisms
commute with the maps of braids, of the exchanges of opposite parallels and of the dotted annuli,
so they make up an isomorphism of the colimits, which keeps the bidegrees.

## Main results

* `Supplements.exists_cabledColimit_equiv_of_cables`: isomorphic homologies of the cables have
  isomorphic colimits.
* `Supplements.exists_cabledColimit_equiv_cabledColimit`: **any two algebras of the homology of
  `gl₂` foams have isomorphic colimits**.
-/

open scoped Manifold DirectSum
open Metric Lasagna StatementNotions StatementNotions.CabledColimit

noncomputable section

namespace Supplements

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L}

section Natural

variable {k : Type} [Field k] {K K' : {A : Theory.{0} k 2 // FoamCat.IsFoamKhRAlgebra A}}

/-- **Isomorphic homologies have isomorphic colimits.**  Let isomorphisms `θ` between the homologies
of the cables in two lasagna algebras carry the maps of the permutations and of the dotted annuli of
the one to those of the other.  Then they make up an isomorphism of the colimits, which keeps the
bidegrees. -/
theorem exists_cabledColimit_equiv_of_cables
    (θ : ∀ c d, K.1.space (cable T c) d ≃ₗ[k] K'.1.space (cable T c) d)
    (hP : ∀ c σ f, IsStrandPermutation K T (c := c) σ f →
      IsStrandPermutation K' T σ fun d => (θ c d).conj (f d))
    (hP' : ∀ c σ f, IsStrandPermutation K' T (c := c) σ f →
      IsStrandPermutation K T σ fun d => (θ c d).symm.conj (f d))
    (hQ : ∀ c i φ, IsPairInsertion K T (c := c) i φ →
      IsPairInsertion K' T i fun d => (θ _ _).toLinearMap ∘ₗ φ d ∘ₗ (θ c d).symm.toLinearMap)
    (hQ' : ∀ c i φ, IsPairInsertion K' T (c := c) i φ →
      IsPairInsertion K T i fun d => (θ _ _).symm.toLinearMap ∘ₗ φ d ∘ₗ (θ c d).toLinearMap)
    (α : Fin m → ℤ) : ∃ e : CabledColimit K T α ≃ₗ[k] CabledColimit K' T α,
      (∀ c hc d v, e (mk c hc d v) = mk c hc d (θ c d v)) ∧
        ∀ p, (gradedPiece K T α p).map e.toLinearMap = gradedPiece K' T α p := by
  let F : CableSum K.1 T α ≃ₗ[k] CableSum K'.1 T α :=
    DirectSum.congrLinearEquiv fun q : Multiplicity α × (ℤ × ℤ) => θ q.1.1 q.2
  have hF : ∀ c d v, F (cableClass K.1 T c d v) = cableClass K'.1 T c d (θ c.1 d v) := fun c d v =>
    DirectSum.lmap_lof (fun q : Multiplicity α × (ℤ × ℤ) => (θ q.1.1 q.2).toLinearMap) (c, d) v
  have hr : F '' relators K.1 T α (fun _ => IsStrandPermutation K T)
        (fun _ => IsPairInsertion K T) =
      relators K'.1 T α (fun _ => IsStrandPermutation K' T) fun _ => IsPairInsertion K' T := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨c, σ, f, hf, d, v, rfl⟩ | ⟨c, i, φ, hφ, d, v, rfl⟩, rfl⟩
      · exact .inl ⟨c, σ, _, hP _ _ _ hf, d, θ c.1 d v, by simp [hF]⟩
      · exact .inr ⟨c, i, _, hQ _ _ _ hφ, d, θ c.1 d v, (map_sub F _ _).trans
          (congrArg₂ (· - ·) (hF c d v) ((hF (c.addPair i) (d + (0, 2)) (φ d v)).trans
            (congrArg (cableClass K'.1 T (c.addPair i) (d + (0, 2))) (by simp; rfl))))⟩
    · rintro _ (⟨c, σ, f, hf, d, v, rfl⟩ | ⟨c, i, φ, hφ, d, v, rfl⟩)
      · exact ⟨_, .inl ⟨c, σ, _, hP' _ _ _ hf, d, (θ c.1 d).symm v, rfl⟩, by simp [hF]⟩
      · refine ⟨_, .inr ⟨c, i, _, hQ' _ _ _ hφ, d, (θ c.1 d).symm v, rfl⟩, (map_sub F _ _).trans
          (congrArg₂ (· - ·) ((hF c d _).trans (by simp)) ((hF (c.addPair i) (d + (0, 2)) _).trans
            (congrArg (cableClass K'.1 T (c.addPair i) (d + (0, 2))) ?_)))⟩
        exact ((θ _ _).apply_symm_apply _).trans (congrArg (φ d) (by simp))
  obtain ⟨e₁, h₁⟩ := exists_cabledColimit_equiv_quotient (K := K) (T := T) (α := α)
  obtain ⟨e₂, h₂⟩ := exists_cabledColimit_equiv_quotient (K := K') (T := T) (α := α)
  let q := Submodule.Quotient.equiv _ _ F ((Submodule.map_span _ _).trans
    (congrArg (Submodule.span k) hr))
  let e := e₁ ≪≫ₗ q ≪≫ₗ e₂.symm
  have he : ∀ c hc d v, e (mk c hc d v) = mk c hc d (θ c d v) := fun c hc d v => by
    refine e₂.symm_apply_eq.2 (Eq.trans ?_ (h₂ c hc d _).symm)
    exact (congrArg q (h₁ c hc d v)).trans (congrArg Submodule.Quotient.mk (hF ⟨c, hc⟩ d v))
  refine ⟨e, he, fun p => ?_⟩
  rw [gradedPiece_eq_span, gradedPiece_eq_span, Submodule.map_span]
  refine congrArg _ (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨_, ⟨c, hc, d, v, h, rfl⟩, rfl⟩
    exact ⟨c, hc, d, _, h, he c hc d v⟩
  · rintro _ ⟨c, hc, d, v, h, rfl⟩
    exact ⟨_, ⟨c, hc, d, (θ c d).symm v, h, rfl⟩, (he c hc d _).trans
      (congrArg (mk c hc d) ((θ c d).apply_symm_apply v))⟩

end Natural

variable {k : Type} [Field k] [CharZero k]

section Generators

variable {A A' : Theory.{0} k 2} (hA : A.IsKhRTwo) (hA' : A'.IsKhRTwo)
  {θ : ∀ c p, A.space (cable T c) p ≃ₗ[k] A'.space (cable T c) p}
  (hθ : ∀ c c' (E : Diagram (fun _ : Unit => cable T c) (cable T c')), E.IsTubularShell T →
    ∀ v, A'.totalMap E (DirectSum.congrLinearEquiv (θ c) v) =
      DirectSum.congrLinearEquiv (θ c') (A.totalMap E v))

include hA hA' hθ

/-- **The maps of the permutations of parallels** are carried to those of the permutations by
isomorphisms that commute with the collared diagrams in the cone over the tube. -/
theorem isStrandPermutation_conj {c : (Fin m → ℕ) × (Fin m → ℕ)}
    {σ : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))}
    {f : ∀ d : ℤ × ℤ, Module.End k (A.space (cable T c) d)}
    (h : IsStrandPermutation.InTheory A T σ f) :
    IsStrandPermutation.InTheory A' T σ fun d => (θ c d).conj (f d) := by
  have acts : ∀ {c} {E : Diagram (fun _ : Unit => cable T c) (cable T c)}
      (_ : ∀ v, A'.totalMap E (DirectSum.congrLinearEquiv (θ c) v) =
        DirectSum.congrLinearEquiv (θ c) (A.totalMap E v))
      {f : ∀ d : ℤ × ℤ, Module.End k (A.space (cable T c) d)} (_ : ActsBy A E f),
      ActsBy A' E fun d => (θ c d).conj (f d) := fun {c E} hE {f} hf d v => by
    have h := hE (DirectSum.of (fun p => A.space (cable T c) p) d ((θ c d).symm v))
    rw [congrLinearEquiv_of, LinearEquiv.apply_symm_apply, Theory.totalMap_of, Theory.totalMap_of,
      hf, congrLinearEquiv_of] at h
    exact h
  induction h using IsStrandPermutation.InTheory.induction with
  | braid b E f hE hf =>
    refine .braid hE (acts (fun v => ?_) hf)
    obtain ⟨D, hD, h⟩ := exists_isTubularShell_of_isBraid hE
    rw [h (hA.factorsThroughSymmetricGroups T), h (hA'.factorsThroughSymmetricGroups T)]
    exact hθ _ _ D hD v
  | exchange i E f hE hf =>
    convert IsStrandPermutation.InTheory.exchange hE
      (acts (hθ _ _ E (isTubularShell_of_isCapCup hE)) hf) using 1
    funext d
    simp [map_sub, LinearEquiv.conj_id, Module.End.one_eq_id]
  | mul hσ hτ h₁ h₂ =>
    convert h₁.mul h₂ using 1
    exact funext fun d => LinearEquiv.conj_comp _ _ _

/-- **The maps of the dotted annuli** are carried to those of the dotted annuli by isomorphisms that
commute with the collared diagrams in the cone over the tube. -/
theorem isPairInsertion_comp {c : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}
    {φ : ∀ d : ℤ × ℤ, A.space (cable T c) d →ₗ[k] A.space (cable T (addPair c i))
      (d + (0, 2 * (((2 : ℕ) : ℤ) - 1)))} (h : IsPairInsertion.InTheory A T i φ) :
    IsPairInsertion.InTheory A' T i fun d =>
      (θ (addPair c i) _).toLinearMap ∘ₗ φ d ∘ₗ (θ c d).symm.toLinearMap := by
  obtain ⟨E, x, ⟨hx, hE⟩, h⟩ := h
  obtain ⟨x', hx'⟩ := Theory.exists_isDot_of_isKhRTwo hA'
  obtain ⟨D, hD, hDm⟩ := exists_isTubularShell_bareMap T c i
  obtain ⟨H, hH, hHm⟩ := exists_isTubularShell_dot T (Strand.newPos c i)
  have key : ∀ v, A'.strandDot T (Strand.newPos c i) x'
      (A'.bareMap T c i (DirectSum.congrLinearEquiv (θ c) v)) =
        DirectSum.congrLinearEquiv (θ (addPair c i))
          (A.strandDot T (Strand.newPos c i) x (A.bareMap T c i v)) := fun v => by
    have h := hθ _ _ H hH (A.totalMap D v)
    rw [← hθ _ _ D hD v, hHm hA hx, hHm hA' hx', hDm, hDm] at h
    exact smul_right_injective _ (two_ne_zero (α := k)) (by simpa using h)
  refine ⟨E, x', ⟨hx', hE⟩, fun d v => ?_⟩
  have hv := key (DirectSum.of (fun p => A.space (cable T c) p) d ((θ c d).symm v))
  rw [congrLinearEquiv_of, LinearEquiv.apply_symm_apply] at hv
  have e := LinearMap.congr_fun (A.dotMap_eq_strandDot_comp_bareMap hE (by simp) x)
    (DirectSum.of (fun p => A.space (cable T c) p) d ((θ c d).symm v))
  have e' := LinearMap.congr_fun (A'.dotMap_eq_strandDot_comp_bareMap hE (by simp) x')
    (DirectSum.of (fun p => A'.space (cable T c) p) d v)
  exact (A'.dotMap_of E x' d v).symm.trans (e'.trans (hv.trans ((congrArg _ (e.symm.trans
    ((A.dotMap_of E x d _).trans (h d _)))).trans (congrLinearEquiv_of _ _ _))))

end Generators

/-- **The colimit does not depend on the lasagna algebra**: any two algebras of the homology of
`gl₂` foams have isomorphic homologies of the cables, and these isomorphisms make up an isomorphism
of the colimits, which keeps the bidegrees. -/
theorem exists_cabledColimit_equiv_cabledColimit
    (K K' : {A : Theory.{0} k 2 // FoamCat.IsFoamKhRAlgebra A}) (T : Knot.Tube L) (α : Fin m → ℤ) :
    ∃ (θ : ∀ c d, K.1.space (cable T c) d ≃ₗ[k] K'.1.space (cable T c) d)
      (e : CabledColimit K T α ≃ₗ[k] CabledColimit K' T α),
      (∀ c hc d v, e (mk c hc d v) = mk c hc d (θ c d v)) ∧
        ∀ p, (gradedPiece K T α p).map e.toLinearMap = gradedPiece K' T α p := by
  have hK := GlTwo.isKhRTwo_of_isFoamKhRAlgebra K.2
  have hK' := GlTwo.isKhRTwo_of_isFoamKhRAlgebra K'.2
  obtain ⟨θ, hθ⟩ := exists_cableEquiv K.2 K'.2 T
  have hs : ∀ c v, DirectSum.congrLinearEquiv (θ c)
      (DirectSum.congrLinearEquiv (fun p => (θ c p).symm) v) = v := fun c =>
    (DirectSum.congrLinearEquiv (θ c)).apply_symm_apply
  have hθ' : ∀ c c' (E : Diagram (fun _ : Unit => cable T c) (cable T c')), E.IsTubularShell T →
      ∀ v, K.1.totalMap E (DirectSum.congrLinearEquiv (fun p => (θ c p).symm) v) =
        DirectSum.congrLinearEquiv (fun p => (θ c' p).symm) (K'.1.totalMap E v) :=
    fun c c' E hE v => (DirectSum.congrLinearEquiv (θ c')).injective
      ((hθ c c' E hE _).symm.trans ((congrArg _ (hs c v)).trans (hs c' _).symm))
  obtain ⟨e, he, hp⟩ := exists_cabledColimit_equiv_of_cables θ
    (fun _ _ _ => isStrandPermutation_conj hK hK' hθ)
    (fun _ _ _ => isStrandPermutation_conj hK' hK hθ')
    (fun _ _ _ => isPairInsertion_comp hK hK' hθ)
    (fun _ _ _ => isPairInsertion_comp hK' hK hθ') α
  exact ⟨θ, e, he, hp⟩

end Supplements

end
