import Canon.HomologyCylinder.Surface
import Canon.Lemmas.Links2.SurfaceWord.BoundaryAut
import Canon.Lemmas.Links2.SurfaceWord.Twists
import Canon.Published2.SurfaceWord.Subsurface

/-!
# Tests for the mapping classes of a subsurface

Extensions by the identity act on the generators as they should, compose, and are injective. For a
topological surface with a basis of its fundamental group in which the boundary is the surface word,
the mapping classes are the automorphisms that fix the loops in the boundary. The extension is the one
of `Published3.BoundaryAut.stabilise` for consecutive handles.
-/

namespace Published2.SubsurfaceSanity

open FreeGroup (of map)
open SurfaceWord

section Extend

variable {X Y Z : Type*}

/-- Two automorphisms of a free group are equal if they agree on the generators. -/
theorem mulAut_ext {φ ψ : MulAut (FreeGroup X)} (h : ∀ x, φ (of x) = ψ (of x)) : φ = ψ :=
  MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ h)

/-- Value. The automorphism of the infinite cyclic group that inverts the generator `x₀`, extended
to the free group on `x₀` and `x₁`, inverts `x₀` and fixes `x₁`. -/
theorem extendAut_inv (φ : MulAut (FreeGroup (Fin 1))) (hφ : φ (of 0) = (of 0)⁻¹) :
    extendAut Fin.castSuccEmb φ (of (0 : Fin 2)) = (of (0 : Fin 2))⁻¹ ∧
      extendAut Fin.castSuccEmb φ (of (1 : Fin 2)) = of (1 : Fin 2) := by
  constructor
  · have h := extendAut_map Fin.castSuccEmb φ (of 0)
    rw [hφ, FreeGroup.map.of, map_inv, FreeGroup.map.of] at h
    exact h
  · refine extendAut_of _ _ ?_
    rintro ⟨i, hi⟩
    fin_cases i
    exact absurd hi (by decide)

/-- Property. An extension to the same set changes nothing. -/
theorem extendAut_refl (φ : MulAut (FreeGroup X)) : extendAut (.refl X) φ = φ := by
  refine mulAut_ext fun x => ?_
  have h := extendAut_map (.refl X) φ (of x)
  rw [FreeGroup.map.of] at h
  exact h.trans (FreeGroup.map.id _)

/-- Property. Extensions compose. -/
theorem extendAut_trans (e : X ↪ Y) (f : Y ↪ Z) (φ : MulAut (FreeGroup X)) :
    extendAut (e.trans f) φ = extendAut f (extendAut e φ) := by
  refine mulAut_ext fun z => ?_
  by_cases hz : z ∈ Set.range f
  · obtain ⟨y, rfl⟩ := hz
    rw [← FreeGroup.map.of (f := f), extendAut_map]
    by_cases hy : y ∈ Set.range e
    · obtain ⟨x, rfl⟩ := hy
      rw [← FreeGroup.map.of (f := e), extendAut_map, FreeGroup.map.comp, FreeGroup.map.comp]
      exact extendAut_map (e.trans f) φ (of x)
    · rw [extendAut_of e φ hy, FreeGroup.map.of]
      refine extendAut_of _ _ ?_
      rintro ⟨x, hx⟩
      exact hy ⟨x, f.injective hx⟩
  · rw [extendAut_of f _ hz]
    refine extendAut_of _ _ ?_
    rintro ⟨x, rfl⟩
    exact hz ⟨e x, rfl⟩

/-- Property. An extension determines the automorphism. -/
theorem extendAut_injective (e : X ↪ Y) : Function.Injective (extendAut e) := by
  intro φ ψ h
  refine mulAut_ext fun x => FreeGroup.map_injective e.injective ?_
  rw [← extendAut_map, ← extendAut_map, h]

end Extend

section Subsurface

/-- Value. The twist about the curve `b` of a torus, as a mapping class of the second of three
handles, is the twist about the curve `b 1`. -/
theorem subsurface_twist : subsurface (show 1 + 1 ≤ 3 by decide) (twist 0) = twist (1 : Fin 3) := by
  have h := subsurface_of (show 1 + 1 ≤ 3 by decide) (twist 0)
  have h' (i : Fin 3) (hi : i.1 < 1 ∨ 1 + 1 ≤ i.1) :=
    subsurface_of_outside (show 1 + 1 ≤ 3 by decide) (twist 0) hi
  refine stabilizer_ext (fun i => ?_) fun i => ?_
  · rw [twist_a]
    fin_cases i
    · exact (h' 0 (by decide)).1
    · refine (h (.inl 0)).trans ?_
      rw [twist_a, if_pos rfl, map_mul, FreeGroup.map.of, FreeGroup.map.of]
      rfl
    · exact (h' 2 (by decide)).1
  · rw [twist_b]
    fin_cases i
    · exact (h' 0 (by decide)).2
    · refine (h (.inr 0)).trans ?_
      rw [twist_b, FreeGroup.map.of]
      rfl
    · exact (h' 2 (by decide)).2

/-- Property. The surface is a subsurface of itself. -/
theorem subsurface_self {g : ℕ} (φ : stabilizer g) : subsurface (Nat.zero_add g).le φ = φ := by
  refine Subtype.ext (mulAut_ext fun x => ?_)
  have h := subsurface_of (Nat.zero_add g).le φ x
  rw [handles_self] at h
  exact h.trans (FreeGroup.map.id _)

/-- Property. The maps of subsurfaces compose. -/
theorem subsurface_trans {p k q l g : ℕ} (h : p + k ≤ l) (h' : q + l ≤ g) (h'' : q + p + k ≤ g)
    (φ : stabilizer k) : subsurface h'' φ = subsurface h' (subsurface h φ) := by
  have h0 : handles h'' = (handles h).trans (handles h') := by
    ext (i | i)
    · exact congrArg Sum.inl (Fin.ext (Nat.add_assoc _ _ _))
    · exact congrArg Sum.inr (Fin.ext (Nat.add_assoc _ _ _))
  refine Subtype.ext ?_
  change extendAut (handles h'') φ.1 = extendAut (handles h') (extendAut (handles h) φ.1)
  rw [h0, extendAut_trans]

/-- Property. Adding handles does not identify mapping classes. -/
theorem subsurface_injective {p k g : ℕ} (h : p + k ≤ g) : Function.Injective (subsurface h) :=
  fun _ _ h' => Subtype.ext (extendAut_injective _ (congrArg Subtype.val h'))

/-- Neighbour. With the other names for the generators the extension is
`Published3.BoundaryAut.stabilise`, for the choice of the handles `p, …, p + k - 1`. -/
theorem stabilise_toBoundaryAut {p k g : ℕ} (h : p + k ≤ g) (φ : stabilizer k) :
    Published3.BoundaryAut.stabilise (consecutive h) (toBoundaryAut k φ).1 =
      (toBoundaryAut g (subsurface h φ)).1 :=
  (toBoundaryAut_subsurface h φ).symm

/-- Neighbour. Let `S` be a surface of genus `g` with one boundary circle and `b` a basis of its
fundamental group in which the loops of the boundary are the powers of the surface word. In the
coordinates of `b` the automorphisms that fix the loops of the boundary are those that fix the
surface word. -/
theorem mem_stabilizer_iff {g : ℕ} (S : Surface.OneBoundary g)
    (b : FreeGroupBasis (Fin g ⊕ Fin g) (FundamentalGroup S.carrier S.basepoint))
    (hb : Set.range (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(S.boundary, S.carrier))
        ⟨S.basepoint, S.basepoint_mem⟩) =
      Subgroup.zpowers (b.repr.symm (SurfaceGroup.relator g)))
    (φ : MulAut (FundamentalGroup S.carrier S.basepoint)) :
    φ ∈ S.boundaryStabilizer ↔ MulAut.congr b.repr φ ∈ stabilizer g := by
  rw [Surface.OneBoundary.boundaryStabilizer, hb, mem_fixingSubgroup_iff]
  constructor
  · intro h
    have := h _ (Subgroup.mem_zpowers _)
    exact (congrArg b.repr this).trans (b.repr.apply_symm_apply _)
  · rintro h _ ⟨n, rfl⟩
    have h1 : φ (b.repr.symm (SurfaceGroup.relator g)) = b.repr.symm (SurfaceGroup.relator g) :=
      (b.repr.symm_apply_apply _).symm.trans (congrArg b.repr.symm h)
    change φ (b.repr.symm (SurfaceGroup.relator g) ^ n) = _
    rw [map_zpow, h1]

end Subsurface

end Published2.SubsurfaceSanity
