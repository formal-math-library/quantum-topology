/-
Tests for the vectors of the framed links in a 3-manifold.
-/
import Canon.Lemmas.Skein.ModuleLift
import Canon.Published2.BHMV.LinkVectors
import Canon.WRT.TQFT.Sanity

/-!
# Tests for the vectors of the framed links in a 3-manifold

* The vectors of all 3-manifolds with boundary `S` together span `V_p(S)`.
* Their span for one 3-manifold is the image of its skein module, where links are sent to their
  vectors.
* The empty 3-manifold has one vector only, which is not zero, so the set is not a subspace.
* The 3-sphere has two different vectors at a primitive eighth root of unity.
* Where the constant `η` vanishes, a 3-manifold with a point has only the vector zero.
-/

namespace Published2.BHMV.LinkVectorsSanity

open BordismB

open scoped Manifold ContDiff

variable (p : ℕ) (A : ℂˣ)

/-- The vectors of all 3-manifolds with boundary `S` span `V_p(S)`. -/
theorem span_linkVectors_eq_top (S : ExtendedSurface) :
    Submodule.span ℂ {v : WRT.StateSpace p A S | ∃ (E : ExtendedSurface)
      (_ : IsEmpty E.surface.carrier) (M : ExtendedBordismB E S), v ∈ linkVectors p A M} = ⊤ :=
  WRT.TQFTSanity.span_mk_eq_top p A S

variable {p A} in
/-- Let `f` send the skeins of the 3-manifold `M` to their vectors, as the theory does for a
handlebody. Then the vectors of the links in `M` span the image of `f`. -/
theorem span_linkVectors_eq_range {E S : ExtendedSurface} [IsEmpty E.surface.carrier]
    (M : ExtendedBordismB E S)
    (f : Skein.SkeinModule M.toBordismB.orientation ℂ A →ₗ[ℂ] WRT.StateSpace p A S)
    (hf : ∀ L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier,
      f (Skein.SkeinModule.mk M.toBordismB.orientation ℂ A L) = WRT.StateSpace.mk p A M L) :
    Submodule.span ℂ (linkVectors p A M) = LinearMap.range f := by
  rw [LinearMap.range_eq_map, ← Skein.SkeinModule.span_range_mk, Submodule.map_span,
    ← Set.range_comp]
  exact congrArg (fun g => Submodule.span ℂ (Set.range g)) (funext fun L => (hf L).symm)

/-- The only framed link in the empty 3-manifold is the empty one: it gives one vector, which is
not zero. So the set is not a subspace. -/
theorem linkVectors_emptyManifold :
    ∃ v : WRT.StateSpace p A ExtendedSurface.empty, v ≠ 0 ∧
      linkVectors p A
        (⟨emptyBordism _ _, 0⟩ : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) =
          {v} := by
  have : IsEmpty (WRT.TQFTSanity.emptyManifold 0).toBordismB.carrier :=
    inferInstanceAs (IsEmpty (emptyBordism (ClosedOrientedManifold.empty 2)
      (ClosedOrientedManifold.empty 2)).carrier)
  refine ⟨_, WRT.TQFTSanity.mk_emptyManifold_ne_zero p A, Set.eq_singleton_iff_unique_mem.2
    ⟨⟨∅, rfl⟩, ?_⟩⟩
  rintro _ ⟨L, rfl⟩
  exact congrArg _ (Skein.FramedLink.ext (Subsingleton.elim _ _))

/-- At a primitive eighth root of unity the links in the 3-sphere give at least two vectors. -/
theorem nontrivial_linkVectors_sphere (hA : (A : ℂ) ^ 2 = Complex.I) :
    (linkVectors 4 A (⟨BordismB.sphere 2, 0⟩ :
      ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)).Nontrivial := by
  obtain ⟨L, hL⟩ := WRT.TQFTSanity.exists_mk_extendedSphere_ne A hA
  exact ⟨_, ⟨L, rfl⟩, _, ⟨∅, rfl⟩, hL⟩

/-- Where the constant `η` vanishes, every link in a 3-manifold with a point gives the vector
zero. -/
theorem linkVectors_eq_zero {E S : ExtendedSurface} [IsEmpty E.surface.carrier]
    (M : ExtendedBordismB E S) [Nonempty M.toBordismB.carrier] (hη : WRT.eta p A = 0) :
    linkVectors p A M = {0} := by
  have h := fun L => WRT.TQFTSanity.mk_eq_zero_of_eta_eq_zero p A M L hη
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨∅, h ∅⟩, ?_⟩
  rintro _ ⟨L, rfl⟩
  exact h L

end Published2.BHMV.LinkVectorsSanity
