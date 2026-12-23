import Canon.Other.Proofs.Lemmas.StableHomotopy.ColimitHomotopy
import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreMap
import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreNull
import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreSequence

/-!
# Homotopy fibres of composites and of inclusions into colimits

The boundary of a homotopy fibre is natural and the sequence `π (F) → π (fib) → π (E) → π (F)` is
exact. So the homotopy fibres of two maps and of their composite form an exact sequence, and the
stable homotopy of the fibre of the inclusion of a stage in a colimit comes from the fibres of the
transition maps.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

namespace Spectrum

open CategoryTheory

variable {E F E' F' : Spectrum} {k : ℤ}

/-- The maps on stable homotopy keep differences. -/
theorem stableHomotopyMap_sub (φ : E ⟶ F) (a b : E.StableHomotopyGroup k) :
    stableHomotopyMap φ k (a - b) = stableHomotopyMap φ k a - stableHomotopyMap φ k b :=
  map_sub ((homotopyGroupFunctor k).map φ).hom a b

/-- A class of the source that goes to zero comes from the fibre. -/
theorem exists_fibreProjection_of_map_eq_zero (φ : E ⟶ F) (c : E.StableHomotopyGroup k)
    (hc : stableHomotopyMap φ k c = 0) :
    ∃ d, stableHomotopyMap (fibreProjection φ) k d = c :=
  exists_fibreProjection_eq φ (n := (-k).toNat) (m := k.toNat) c (by omega) hc

/-- A class of the fibre with zero projection is a boundary. -/
theorem exists_boundaryHom_eq (φ : E ⟶ F) (c : (homotopyFibre φ).StableHomotopyGroup k)
    (hc : stableHomotopyMap (fibreProjection φ) k c = 0) : ∃ β, boundaryHom φ k β = c := by
  obtain ⟨d, rfl⟩ := exists_fibreBoundary_eq φ c hc
  exact ⟨F.loopHomotopyEquiv k d,
    congrArg (stableHomotopyMap (fibreBoundary φ) k) (Equiv.symm_apply_apply _ d)⟩

/-- The equivalence with the stable homotopy of the loop spectrum is natural. -/
theorem loopHomotopyEquiv_map (φ : E ⟶ F) (c : E.loop.StableHomotopyGroup k) :
    F.loopHomotopyEquiv k (stableHomotopyMap (loopMap φ) k c) =
      stableHomotopyMap φ (k + 1) (E.loopHomotopyEquiv k c) := by
  obtain ⟨a⟩ := c
  rfl

/-- The boundary of a class is zero only when the class comes from the source. -/
theorem exists_map_eq_of_boundaryHom_eq_zero (φ : E ⟶ F) (β : F.StableHomotopyGroup (k + 1))
    (hβ : boundaryHom φ k β = 0) : ∃ x, stableHomotopyMap φ (k + 1) x = β := by
  obtain ⟨d, hd⟩ := exists_loopMap_eq φ ((F.loopHomotopyEquiv k).symm β) hβ
  exact ⟨E.loopHomotopyEquiv k d,
    (loopHomotopyEquiv_map φ d).symm.trans ((Equiv.eq_symm_apply _).1 hd)⟩

/-- The boundary is natural. -/
theorem boundaryHom_natural {φ : E ⟶ F} {φ' : E' ⟶ F'} {a : E ⟶ E'} {b : F ⟶ F'}
    (w : φ ≫ b = a ≫ φ') (β : F.StableHomotopyGroup (k + 1)) :
    stableHomotopyMap (fibreMap a b w) k (boundaryHom φ k β) =
      boundaryHom φ' k (stableHomotopyMap b (k + 1) β) := by
  obtain ⟨d, rfl⟩ := (F.loopHomotopyEquiv k).surjective β
  have sc : fibreBoundary φ ≫ fibreMap a b w = loopMap b ≫ fibreBoundary φ' :=
    Hom.ext (funext fun n => ContinuousMap.ext fun (p : Path _ _) =>
      Subtype.ext (Prod.ext (a.map_base n) (ContinuousMap.ext fun _ => rfl)))
  rw [← loopHomotopyEquiv_map b d]
  refine (congrArg (stableHomotopyMap (fibreMap a b w) k)
    (congrArg (stableHomotopyMap (fibreBoundary φ) k) (Equiv.symm_apply_apply _ d))).trans ?_
  refine (stableHomotopyMap_square sc k d).trans ?_
  exact (congrArg (stableHomotopyMap (fibreBoundary φ') k) (Equiv.symm_apply_apply _ _)).symm

/-- The map of fibres lies over the map of sources. -/
theorem stableHomotopyMap_fibreMap_projection {φ : E ⟶ F} {φ' : E' ⟶ F'} {a : E ⟶ E'}
    {b : F ⟶ F'} (w : φ ≫ b = a ≫ φ') (c : (homotopyFibre φ).StableHomotopyGroup k) :
    stableHomotopyMap (fibreProjection φ') k (stableHomotopyMap (fibreMap a b w) k c) =
      stableHomotopyMap a k (stableHomotopyMap (fibreProjection φ) k c) :=
  stableHomotopyMap_square (show fibreMap a b w ≫ fibreProjection φ' = fibreProjection φ ≫ a
    from rfl) k c

/-- A map with stably trivial fibre in degree `k` is one to one there. -/
theorem injective_of_subsingleton_homotopyFibre (φ : E ⟶ F)
    (h : Subsingleton ((homotopyFibre φ).StableHomotopyGroup k)) :
    Function.Injective (stableHomotopyMap φ k) := by
  refine (injective_iff_map_eq_zero ((homotopyGroupFunctor k).map φ).hom).2 fun c hc => ?_
  obtain ⟨d, rfl⟩ := exists_fibreProjection_of_map_eq_zero φ c hc
  exact (congrArg _ (Subsingleton.elim d 0)).trans (stableHomotopyMap_zero _ _)

/-- A map with stably trivial fibre in degree `k` is onto one degree up. -/
theorem surjective_of_subsingleton_homotopyFibre (φ : E ⟶ F)
    (h : Subsingleton ((homotopyFibre φ).StableHomotopyGroup k)) :
    Function.Surjective (stableHomotopyMap φ (k + 1)) := fun β =>
  exists_map_eq_of_boundaryHom_eq_zero φ β (Subsingleton.elim _ _)

section Composite

variable {G : Spectrum} (ψ : E ⟶ F) (χ : F ⟶ G)

/-- The fibre of the first map goes to that of the composite, and this to that of the second,
by zero on stable homotopy. -/
theorem stableHomotopyMap_fibreMap_fibreMap (d : (homotopyFibre ψ).StableHomotopyGroup k) :
    stableHomotopyMap (fibreMap ψ (𝟙 G) (Category.comp_id (ψ ≫ χ))) k
      (stableHomotopyMap (fibreMap (𝟙 E) χ (Category.id_comp (ψ ≫ χ)).symm) k d) = 0 := by
  have e : fibreMap (𝟙 E) χ (Category.id_comp (ψ ≫ χ)).symm ≫
        fibreMap ψ (𝟙 G) (Category.comp_id (ψ ≫ χ)) =
      fibreMap (φ' := 𝟙 F) ψ (𝟙 F) rfl ≫
        fibreMap (φ' := χ) (𝟙 F) χ rfl :=
    Hom.ext (funext fun n => ContinuousMap.ext fun _ => rfl)
  refine (congrFun (stableHomotopyMap_comp _ _ k) d).symm.trans ?_
  rw [e, stableHomotopyMap_comp, Function.comp_apply,
    (subsingleton_stableHomotopy_fibre_id F k).elim (stableHomotopyMap _ k d) 0,
    stableHomotopyMap_zero]

/-- Exactness at the fibre of a composite: a class that goes to zero in the fibre of the second
map comes from that of the first. -/
theorem exists_fibreMap_eq (c : (homotopyFibre (ψ ≫ χ)).StableHomotopyGroup k)
    (hc : stableHomotopyMap (fibreMap ψ (𝟙 G) (Category.comp_id (ψ ≫ χ))) k c = 0) :
    ∃ d, stableHomotopyMap (fibreMap (𝟙 E) χ (Category.id_comp (ψ ≫ χ)).symm) k d = c := by
  have hψ : stableHomotopyMap ψ k (stableHomotopyMap (fibreProjection (ψ ≫ χ)) k c) = 0 :=
    (stableHomotopyMap_fibreMap_projection _ c).symm.trans
      ((congrArg _ hc).trans (stableHomotopyMap_zero _ _))
  obtain ⟨d, hd⟩ := exists_fibreProjection_of_map_eq_zero ψ _ hψ
  obtain ⟨β, hβ⟩ := exists_boundaryHom_eq (ψ ≫ χ)
    (c - stableHomotopyMap (fibreMap (𝟙 E) χ (Category.id_comp (ψ ≫ χ)).symm) k d) (by
      rw [stableHomotopyMap_sub, stableHomotopyMap_fibreMap_projection, hd, stableHomotopyMap_id,
        id, sub_self])
  have h₀ : boundaryHom χ k β = 0 := by
    have e := (boundaryHom_natural (Category.comp_id (ψ ≫ χ)) β).symm
    rw [stableHomotopyMap_id, id, hβ, stableHomotopyMap_sub, hc,
      stableHomotopyMap_fibreMap_fibreMap, sub_self] at e
    exact e
  obtain ⟨β', rfl⟩ := exists_map_eq_of_boundaryHom_eq_zero χ β h₀
  refine ⟨d + boundaryHom ψ k β', ?_⟩
  rw [stableHomotopyMap_add, boundaryHom_natural, hβ, add_sub_cancel]

/-- The fibre of a composite is stably trivial where those of the two maps are. -/
theorem subsingleton_homotopyFibre_comp
    (hψ : Subsingleton ((homotopyFibre ψ).StableHomotopyGroup k))
    (hχ : Subsingleton ((homotopyFibre χ).StableHomotopyGroup k)) :
    Subsingleton ((homotopyFibre (ψ ≫ χ)).StableHomotopyGroup k) :=
  subsingleton_of_forall_eq 0 fun c => by
    obtain ⟨d, rfl⟩ := exists_fibreMap_eq ψ χ c (hχ.elim _ _)
    rw [hψ.elim d 0, stableHomotopyMap_zero]

end Composite

section Colimit

variable {E : ℕ ⥤ Spectrum}

/-- The inclusion of a later stage as a map from the fibre of a transition map to that of the
inclusion. -/
def colimitFibreMap (E : ℕ ⥤ Spectrum) {i j : ℕ} (h : i ≤ j) :
    homotopyFibre (E.map (homOfLE h)) ⟶ homotopyFibre (colimitInclusion E i) :=
  fibreMap (𝟙 _) (colimitInclusion E j)
    ((map_comp_colimitInclusion h).trans (Category.id_comp _).symm)

variable (hE : ∀ i q, Topology.IsClosedEmbedding (transition E (Nat.le_succ i) q))
  [HasClosedNewPoints E]
include hE

/-- Every class of the fibre of the inclusion of a stage comes from the fibre of a transition
map. -/
theorem exists_colimitFibreMap_eq {i : ℕ}
    (x : (homotopyFibre (colimitInclusion E i)).StableHomotopyGroup k) :
    ∃ (j : ℕ) (h : i ≤ j) (y : (homotopyFibre (E.map (homOfLE h))).StableHomotopyGroup k),
      stableHomotopyMap (colimitFibreMap E h) k y = x := by
  obtain ⟨j, h, h', e⟩ := (stableHomotopyMap_colimitInclusion_eq_iff hE
    (stableHomotopyMap (fibreProjection (colimitInclusion E i)) k x)
    (0 : (E.obj i).StableHomotopyGroup k)).1
    ((stableHomotopyMap_fibreProjection _ k x).trans (stableHomotopyMap_zero _ _).symm)
  obtain ⟨y, hy⟩ := exists_fibreProjection_of_map_eq_zero _ _
    (e.trans (stableHomotopyMap_zero (E.map (homOfLE h')) k))
  obtain ⟨β, hβ⟩ := exists_boundaryHom_eq (colimitInclusion E i)
    (x - stableHomotopyMap (colimitFibreMap E h) k y) (by
      rw [stableHomotopyMap_sub, colimitFibreMap, stableHomotopyMap_fibreMap_projection, hy,
        stableHomotopyMap_id, id, sub_self])
  obtain ⟨l, β', rfl⟩ := exists_stableHomotopyMap_colimitInclusion hE β
  have hjm : j ≤ max j l := le_max_left j l
  let up : homotopyFibre (E.map (homOfLE h)) ⟶ homotopyFibre (E.map (homOfLE (h.trans hjm))) :=
    fibreMap (𝟙 _) (E.map (homOfLE hjm))
      (by rw [← Functor.map_comp, homOfLE_comp, Category.id_comp])
  let β₁ := stableHomotopyMap (E.map (homOfLE (le_max_right j l))) (k + 1) β'
  refine ⟨max j l, h.trans hjm, stableHomotopyMap up k y + boundaryHom _ k β₁, ?_⟩
  have e₁ : stableHomotopyMap (colimitFibreMap E (h.trans hjm)) k (stableHomotopyMap up k y) =
      stableHomotopyMap (colimitFibreMap E h) k y := by
    have e : up ≫ colimitFibreMap E (h.trans hjm) = colimitFibreMap E h :=
      Hom.ext (funext fun n => ContinuousMap.ext fun p => Subtype.ext (Prod.ext rfl
        (ContinuousMap.ext fun _ => colimitInclusion_transition hjm n _)))
    refine (congrFun (stableHomotopyMap_comp _ _ k) y).symm.trans ?_
    rw [e]
  have e₂ : stableHomotopyMap (colimitFibreMap E (h.trans hjm)) k (boundaryHom _ k β₁) =
      boundaryHom _ k (stableHomotopyMap (colimitInclusion E l) (k + 1) β') := by
    rw [colimitFibreMap, boundaryHom_natural]
    refine congrArg _ ((congrFun (stableHomotopyMap_comp _ _ _) β').symm.trans ?_)
    rw [map_comp_colimitInclusion]
  rw [stableHomotopyMap_add, e₁, e₂, hβ, add_sub_cancel]

/-- The fibre of the inclusion of a stage is stably trivial where those of all transition maps
out of it are. -/
theorem subsingleton_homotopyFibre_colimitInclusion {i : ℕ}
    (h : ∀ (j : ℕ) (hj : i ≤ j),
      Subsingleton ((homotopyFibre (E.map (homOfLE hj))).StableHomotopyGroup k)) :
    Subsingleton ((homotopyFibre (colimitInclusion E i)).StableHomotopyGroup k) :=
  subsingleton_of_forall_eq 0 fun x => by
    obtain ⟨j, hj, y, rfl⟩ := exists_colimitFibreMap_eq hE x
    rw [(h j hj).elim y 0, stableHomotopyMap_zero]

end Colimit

end Spectrum

end StableHomotopy

end Canon

end
