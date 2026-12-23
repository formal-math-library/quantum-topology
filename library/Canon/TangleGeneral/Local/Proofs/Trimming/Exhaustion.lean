import Canon.TangleGeneral.Local.Proofs.Trimming

/-!
# Subdiagrams containing the halved simplices

A subdiagram which all trimmings keep and which contains every halved simplex includes by a weak
equivalence in each space: halving deforms all simplices into it.  The instance in mind is the union of a directed family of
subdiagrams, each of which trimmings keep, such that the halved simplices lie in one of them.
Likewise halving compares two subdiagrams kept by trimmings one of which it carries into the other.

## Main results

* `TangleGeneral.Local.Trimming.isWeakEquivalence_ι_of_halve`: weak equivalences in each space.
* `TangleGeneral.Local.Trimming.isLocal_ι_of_halve_into`: halving into a smaller subdiagram.
* `TangleGeneral.Local.Trimming.isWeakEquivalence_iUnion_ι_of_halve`: unions of such subdiagrams.
-/

open CategoryTheory Simplicial Opposite
open CobordismLow.Tower (halfScale)

noncomputable section

namespace TangleGeneral.Local.Trimming

variable {N : ℕ} {F : Diagram N} {T : Trimming F}

/-- A subdiagram kept by trimmings which contains every halved simplex includes by a weak
equivalence in each space. -/
theorem isWeakEquivalence_ι_of_halve {V : Sub F} (hV : T.IsTrimClosed V)
    (hhalf : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : ℕ} (x : (F.obj K) _⦋l⦌),
      V.Mem (T.trim (halfScale l) x)) (K : (Fin N → SimplexCategory)ᵒᵖ) :
    Canon.IsWeakEquivalence (V.ι.app K) := by
  have hfull : T.IsTrimClosed (Sub.full F) := fun _ _ _ ↦ trivial
  let τ : (Sub.full F).toDiagram ⟶ V.toDiagram := T.halve _ V fun {_ _ x} _ ↦ hhalf x
  have hle : V ≤ Sub.full F := fun _ _ _ _ ↦ trivial
  let u := Sub.homOfLE hle
  have h₁ : u.app K ≫ τ.app K = (T.halve V V fun h ↦ hV _ h).app K := by
    ext L x
    rfl
  have h₂ : τ.app K ≫ u.app K =
      (T.halve (Sub.full F) (Sub.full F) fun h ↦ hfull _ h).app K := by
    ext L x
    rfl
  have h : Canon.IsWeakEquivalence (u.app K) := Canon.IsWeakEquivalence.of_comp_comp
    (h₁ ▸ (HigherCat.Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_halve hV K))
    (h₂ ▸ (HigherCat.Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_halve hfull K))
  have := Sub.isIso_ι_full F
  have hι := h.comp (Canon.IsWeakEquivalence.of_isIso ((Sub.full F).ι.app K))
  rwa [← NatTrans.comp_app, Sub.homOfLE_ι] at hι

/-- Let two subdiagrams include locally in larger ones kept by trimmings, the first of these in
the second, with halving carrying back.  The second is local when the first is. -/
theorem isLocal_ι_of_halve_into {Y U W Z : Sub F}
    {hYW : Y ≤ W} {hUZ : U ≤ Z} (hy : IsLocal (Sub.homOfLE hYW))
    (hu : IsLocal (Sub.homOfLE hUZ)) (hle : W ≤ Z) (hW : T.IsTrimClosed W)
    (hZ : T.IsTrimClosed Z)
    (hhalf : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : ℕ} {x : (F.obj K) _⦋l⦌},
      Z.Mem x → W.Mem (T.trim (halfScale l) x))
    (h : IsLocal Y.ι) : IsLocal U.ι := by
  have hW' : IsLocal W.ι := hy.of_comp_left (by rwa [Sub.homOfLE_ι])
  have hle' : IsLocal (Sub.homOfLE hle) :=
    IsLocal.of_comp_comp (α := Sub.homOfLE hle) (β := T.halve Z W fun hx ↦ hhalf hx)
      (isLocal_halve hW) (isLocal_halve hZ)
  have hZ' : IsLocal Z.ι := hle'.of_comp_left (by rwa [Sub.homOfLE_ι])
  have := hu.comp hZ'
  rwa [Sub.homOfLE_ι] at this

/-- A union of subdiagrams kept by trimmings which contains every halved simplex includes by a
weak equivalence in each space. -/
theorem isWeakEquivalence_iUnion_ι_of_halve {J : Type*} (V : J → Sub F)
    (hV : ∀ j, T.IsTrimClosed (V j))
    (hhalf : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : ℕ} (x : (F.obj K) _⦋l⦌),
      ∃ j, (V j).Mem (T.trim (halfScale l) x)) (K : (Fin N → SimplexCategory)ᵒᵖ) :
    Canon.IsWeakEquivalence ((Sub.iUnion V).ι.app K) :=
  isWeakEquivalence_ι_of_halve (T := T) (V := Sub.iUnion V)
    (fun {_ _} r {_} (h : ∃ j, (V j).Mem _) ↦ h.imp fun j hj ↦ hV j r hj) (fun x ↦ hhalf x) K

end TangleGeneral.Local.Trimming
