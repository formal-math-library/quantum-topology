/-
Mapping classes of a part of a bordered surface.
-/
import Canon.Lemmas.Links2.SurfaceWord.Handles
import Canon.Published2.SurfaceWord.Basic

/-!
# Mapping classes of a subsurface

A homeomorphism of a part of a surface that consists of some consecutive handles extends to the
whole surface by the identity.  On the free fundamental group this is the extension of an
automorphism of the group of some of the generators by the identity on the others.

## Main definitions

* `Published2.SurfaceWord.extendAut e`: the extension of automorphisms to a larger free group.
* `Published2.SurfaceWord.subsurface h`: the extension of mapping classes from the handles
  `p, …, p + k - 1` to the surface of genus `g`.
-/

noncomputable section

namespace Published2.SurfaceWord

open FreeGroup (of lift map)

section Extend

variable {X Y : Type*} (e : X ↪ Y)

/-- The endomorphism of the free group on `Y` which is `f` on the generators from `X` and fixes the
other generators. -/
private def extendHom (f : FreeGroup X →* FreeGroup X) : FreeGroup Y →* FreeGroup Y :=
  lift (Function.extend e (fun x => map e (f (of x))) of)

private theorem extendHom_map (f : FreeGroup X →* FreeGroup X) (w : FreeGroup X) :
    extendHom e f (map e w) = map e (f w) := by
  have h : (extendHom e f).comp (map e) = (map e).comp f := by
    ext x
    simp [extendHom, e.injective.extend_apply]
  exact DFunLike.congr_fun h w

private theorem extendHom_of (f : FreeGroup X →* FreeGroup X) {y : Y} (hy : y ∉ Set.range e) :
    extendHom e f (of y) = of y := by
  rw [extendHom, FreeGroup.lift_apply_of, Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => hy ⟨x, hx⟩]

private theorem extendHom_comp (f f' : FreeGroup X →* FreeGroup X) :
    (extendHom e f).comp (extendHom e f') = extendHom e (f.comp f') := by
  ext y
  by_cases hy : y ∈ Set.range e
  · obtain ⟨x, rfl⟩ := hy
    have h : ∀ f'' : FreeGroup X →* FreeGroup X, extendHom e f'' (of (e x)) = map e (f'' (of x)) :=
      fun f'' => by rw [← extendHom_map, FreeGroup.map.of]
    rw [MonoidHom.comp_apply, h, extendHom_map, h]
    rfl
  · rw [MonoidHom.comp_apply, extendHom_of e _ hy, extendHom_of e _ hy, extendHom_of e _ hy]

private theorem extendHom_id : extendHom e (MonoidHom.id _) = MonoidHom.id _ := by
  ext y
  by_cases hy : y ∈ Set.range e
  · obtain ⟨x, rfl⟩ := hy
    rw [← FreeGroup.map.of (f := e), extendHom_map]
    rfl
  · rw [extendHom_of e _ hy]
    rfl

/-- The extension of an automorphism of the free group on `X` to the free group on a larger set `Y`
by the identity: it acts on the words in the generators from `X` as before and fixes the other
generators. -/
def extendAut : MulAut (FreeGroup X) →* MulAut (FreeGroup Y) where
  toFun φ := MonoidHom.toMulEquiv (extendHom e φ.toMonoidHom) (extendHom e φ⁻¹.toMonoidHom)
    (by rw [extendHom_comp, ← extendHom_id e]
        exact congrArg _ (MonoidHom.ext fun x => φ.symm_apply_apply x))
    (by rw [extendHom_comp, ← extendHom_id e]
        exact congrArg _ (MonoidHom.ext fun x => φ.apply_symm_apply x))
  map_one' := MulEquiv.ext fun x => DFunLike.congr_fun (extendHom_id e) x
  map_mul' φ ψ := MulEquiv.ext fun x => (DFunLike.congr_fun
    (extendHom_comp e φ.toMonoidHom ψ.toMonoidHom) x).symm

theorem extendAut_map (φ : MulAut (FreeGroup X)) (w : FreeGroup X) :
    extendAut e φ (map e w) = map e (φ w) :=
  extendHom_map e φ.toMonoidHom w

theorem extendAut_of (φ : MulAut (FreeGroup X)) {y : Y} (hy : y ∉ Set.range e) :
    extendAut e φ (of y) = of y :=
  extendHom_of e φ.toMonoidHom hy

end Extend

variable {p k g : ℕ} (h : p + k ≤ g)

/-- The map of mapping class groups given by a **subsurface**: the `k` handles `p, …, p + k - 1` of
the surface of genus `g` are a surface of genus `k` with one boundary circle, and a homeomorphism
of it that fixes the boundary extends to the whole surface by the identity.  On the fundamental
groups this is the extension of an automorphism of the free group on the generators of these
handles by the identity on the generators of the other handles.

For `p = 0` and `g = k + n` it is the stabilisation map that adds `n` handles.

See more: putman-johnson-homomorphism-its p.7
See more: hain-looijenga-mapping-class-groups p.6
Convention: mapping classes are given by their action on the free fundamental group, as the automorphisms that fix the boundary word, and the subsurface consists of consecutive handles. -/
def subsurface : stabilizer k →* stabilizer g :=
  ((extendAut (handles h)).comp (stabilizer k).subtype).codRestrict _ fun φ => by
    obtain ⟨u, v, huv, hfix⟩ := exists_relator_eq h
    obtain ⟨hu, hv⟩ := hfix (extendAut (handles h) φ.1).toMonoidHom fun y hy => extendAut_of _ _ hy
    have hφ : φ.1 (SurfaceGroup.relator k) = SurfaceGroup.relator k := φ.2
    change extendAut (handles h) φ.1 _ = _
    rw [huv, map_mul, map_mul, extendAut_map, hφ]
    exact congrArg₂ _ (congrArg₂ _ hu rfl) hv

/-- On the generators of the subsurface the extension is the given automorphism. -/
theorem subsurface_of (φ : stabilizer k) (x : Fin k ⊕ Fin k) :
    (subsurface h φ).1 (of (handles h x)) = map (handles h) (φ.1 (of x)) := by
  rw [← FreeGroup.map.of (f := handles h)]
  exact extendAut_map (handles h) φ.1 (of x)

/-- The extension fixes the generators of the other handles. -/
theorem subsurface_of_outside (φ : stabilizer k) {i : Fin g} (hi : i.1 < p ∨ p + k ≤ i.1) :
    (subsurface h φ).1 (a i) = a i ∧ (subsurface h φ).1 (b i) = b i :=
  ⟨extendAut_of _ φ.1 (inl_notMem_range_handles h hi),
    extendAut_of _ φ.1 (inr_notMem_range_handles h hi)⟩

end Published2.SurfaceWord
