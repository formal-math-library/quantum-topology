import Canon.Lemmas.Subfactor.PrincipalGraphTransport
import Canon.Subfactor.TensorPowerToTower
import Canon.Subfactor.DualPrincipalGraph
import Canon.Subfactor.FactorPrincipalGraph
import Canon.Subfactor.Witnesses.SchurSemisimple

/-!
# The bottom of a Jones tower in place of the subfactor

In a Jones tower of `N ⊆ M` the subalgebra `baseLevel T` of `T 1` is a copy of `N` in `M`. So its
tensor powers are semisimple bimodules with scalar endomorphisms of simple sub-bimodules over
`baseLevel T` or `T 1` on either side, and its two graphs of bimodules are those of `N ⊆ M`.

## Main results

* `SmallIndexSubfactors.isSchurSemisimple_of_algEquiv`: transport along an isomorphism of pairs.
* `SmallIndexSubfactors.isSchurSemisimple_baseLevel`: the four kinds of bimodules.
* `SmallIndexSubfactors.isPrincipalGraph_iff_baseLevel`,
  `SmallIndexSubfactors.isDualPrincipalGraph_iff_baseLevel`: the two graphs.
-/

open scoped TensorProduct

universe u v w

namespace SmallIndexSubfactors

open Subfactor

/-- An isomorphism of algebras that carries `N`, `P`, `Q` onto `N'`, `P'`, `Q'` carries semisimple
tensor powers with scalar endomorphisms of simple sub-bimodules to such tensor powers. -/
theorem isSchurSemisimple_of_algEquiv {M : Type u} [Ring M] [Algebra ℂ M] {M' : Type v} [Ring M']
    [Algebra ℂ M'] (φ : M ≃ₐ[ℂ] M') {N P Q : Subalgebra ℂ M} {N' P' Q' : Subalgebra ℂ M'}
    (hN : ∀ x, φ x ∈ N' ↔ x ∈ N) (hP : ∀ x, φ x ∈ P' ↔ x ∈ P) (hQ : ∀ x, φ x ∈ Q' ↔ x ∈ Q)
    (h : TensorPowerSucc.IsSchurSemisimple N P Q) :
    TensorPowerSucc.IsSchurSemisimple N' P' Q' := by
  intro k
  obtain ⟨hss, hfin, hschur⟩ := h k
  set σ := envEquiv φ hP hQ with hσdef
  set e := TensorPowerSucc.congr φ hN k with hedef
  have he := TensorPowerSucc.congr_smul φ hN hP hQ k
  refine ⟨(isSemisimpleModule_iff _ _).2
    ((Transport.submoduleOrderIso σ e he).complementedLattice_iff.1 hss.toComplementedLattice),
    ?_, fun S' hS' f' => ?_⟩
  · obtain ⟨s, hs⟩ := hfin.fg_top
    refine ⟨Submodule.fg_def.2 ⟨e '' s, s.finite_toSet.image _, ?_⟩⟩
    rw [← Transport.mapSubmodule_span σ e he, hs]
    exact (Transport.submoduleOrderIso σ e he).map_top
  · obtain ⟨S, rfl⟩ : ∃ S, Transport.mapSubmodule σ e he S = S' :=
      ⟨_, Transport.mapSubmodule_mapSubmodule_symm σ e he S'⟩
    let Φ := Transport.homEquiv σ e he e he S S
    obtain ⟨z, hz⟩ :=
      hschur S ((Transport.isSimpleModule_mapSubmodule_iff σ e he S).1 hS') (Φ.symm f')
    refine ⟨z, ?_⟩
    rw [← Φ.apply_symm_apply f', hz, map_smul]
    exact congrArg (z • ·) (LinearMap.ext fun y => (Transport.subEquiv σ e he S).apply_symm_apply y)

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- In a Jones tower the tensor powers of `T 1` over the bottom level are semisimple bimodules,
with scalar endomorphisms of simple sub-bimodules, over the bottom level or `T 1` on either
side. -/
theorem isSchurSemisimple_baseLevel (hJ : IsJonesTower N M T e tr) :
    TensorPowerSucc.IsSchurSemisimple (baseLevel T) (baseLevel T) (baseLevel T) ∧
      TensorPowerSucc.IsSchurSemisimple (baseLevel T) (baseLevel T) ⊤ ∧
      TensorPowerSucc.IsSchurSemisimple (baseLevel T) ⊤ (baseLevel T) ∧
      TensorPowerSucc.IsSchurSemisimple (baseLevel T) ⊤ ⊤ := by
  obtain ⟨hN, hM, hNM, hidx, -, -, -, -, -, ι, hι, -⟩ := hJ
  obtain ⟨h₁, h₂, h₃, h₄⟩ := isSchurSemisimple_tensorPowerSucc N M hN hM hNM hidx
  let φ : ↥M.toSubalgebra ≃ₐ[ℂ] T 1 := ι.toAlgEquiv
  have hφ : ∀ x, φ x ∈ baseLevel T ↔ x ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra :=
    fun x => hι x
  have ht := algEquiv_mem_top_iff φ
  exact ⟨isSchurSemisimple_of_algEquiv φ hφ hφ hφ h₁,
    isSchurSemisimple_of_algEquiv φ hφ hφ ht h₂, isSchurSemisimple_of_algEquiv φ hφ ht hφ h₃,
    isSchurSemisimple_of_algEquiv φ hφ ht ht h₄⟩

/-- The principal graph of `N ⊆ M` is that of the bottom level inside `T 1`. -/
theorem isPrincipalGraph_iff_baseLevel (hJ : IsJonesTower N M T e tr) {V : Type*}
    (Γ : PointedGraph V) :
    VonNeumannAlgebra.IsPrincipalGraph N M Γ ↔ Subfactor.IsPrincipalGraph (baseLevel T) Γ := by
  obtain ⟨hN, hM, hNM, hidx, -, -, -, -, -, ι, hι, -⟩ := hJ
  have h := isPrincipalGraph_iff_of_algEquiv (M := ↥M.toSubalgebra)
    (N := Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) (N' := baseLevel T)
    ι.toAlgEquiv (fun x => hι x) Γ
  exact ⟨fun hg => h.2 hg.2.2.2.2, fun hg => ⟨hN, hM, hNM, hidx, h.1 hg⟩⟩

/-- The dual principal graph of `N ⊆ M` is that of the bottom level inside `T 1`. -/
theorem isDualPrincipalGraph_iff_baseLevel (hJ : IsJonesTower N M T e tr) {V : Type*}
    (Γ : PointedGraph V) :
    VonNeumannAlgebra.IsDualPrincipalGraph N M Γ ↔
      Subfactor.IsDualPrincipalGraph (baseLevel T) Γ := by
  obtain ⟨hN, hM, hNM, hidx, -, -, -, -, -, ι, hι, -⟩ := hJ
  have h := isDualPrincipalGraph_iff_of_algEquiv (M := ↥M.toSubalgebra)
    (N := Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) (N' := baseLevel T)
    ι.toAlgEquiv (fun x => hι x) Γ
  exact ⟨fun hg => h.2 hg.2.2.2.2, fun hg => ⟨hN, hM, hNM, hidx, h.1 hg⟩⟩

end SmallIndexSubfactors
