import Canon.Published2.FreeSpectrumMap

/-!
# Tests for maps out of free spectra

* The map extends the given pointed map of the level `n`, and it is the only map of spectra that
  does.
* It is given by the structure maps: above the level `n` it is the suspension of the given map.
* The map of a simplex takes the simplex of `Δ[k]` to the given one, and every map of spectra out of
  the free spectrum on `Δ[k]` with a disjoint base point is of this kind.
* Naturality.
-/

namespace Published2.FreeSpectrumMapTest

universe u

open CategoryTheory MonoidalCategory Simplicial Limits Opposite
open FreeSpectrum FreeSpectrumMap

variable {K : PointedSSet.{u}} {E F : SSet.Spectrum.{u}}

/-- The pointed simplicial set `K` as the level `n` of its free spectrum. -/
noncomputable def toLevel (n : ℕ) (K : PointedSSet.{u}) : K ⟶ (evaluation n).obj ((free n).obj K) :=
  (adjunction n).unit.app K

/-- Property.  The map extends the given one. -/
theorem toLevel_ofLevel (n : ℕ) (f : K ⟶ Under.mk (E.base n)) :
    toLevel n K ≫ (evaluation n).map (ofLevel n f) = f :=
  ((adjunction n).homEquiv_unit K E _).symm.trans (Equiv.apply_symm_apply _ _)

/-- Property.  It is the only map of spectra that does. -/
theorem eq_ofLevel (n : ℕ) (g : (free n).obj K ⟶ E) :
    g = ofLevel n (toLevel n K ≫ (evaluation n).map g) :=
  (((adjunction n).homEquiv K E).symm_apply_apply g).symm.trans
    (congrArg (ofLevel n) ((adjunction n).homEquiv_unit K E g))

/-- Property.  Maps of spectra change it as they change the level `n`. -/
theorem ofLevel_comp (n : ℕ) (f : K ⟶ Under.mk (E.base n)) (g : E ⟶ F) :
    ofLevel n f ≫ g = ofLevel n (f ≫ (evaluation n).map g) :=
  ((adjunction n).homEquiv_naturality_right_symm f g).symm

/-- Value.  At the level `0` it is the given map, and at the level `m + 1` it takes the suspension
of a simplex to the suspension of its image, by the structure map of the spectrum. -/
theorem ofLevel_zero_app (f : K ⟶ Under.mk (E.base 0)) :
    SSet.Spectrum.Hom.app (ofLevel 0 f) 0 = f.right ∧
      ∀ m, ((free 0).obj K).σ m ≫ SSet.Spectrum.Hom.app (ofLevel 0 f) (m + 1) =
        SSet.Spectrum.Hom.app (ofLevel 0 f) m ▷ Δ[1] ≫ E.σ m :=
  ⟨rfl, fun m => SSet.Spectrum.Hom.σ (ofLevel 0 f) m⟩

/-- The simplex `Δ[k]` in the level `n` of the free spectrum on `Δ[k]` with a disjoint base
point. -/
noncomputable def fundamental (n k : ℕ) :
    ((free n).obj ((disjointBasepoint SSet.{u}).obj Δ[k])).X n _⦋k⦌ :=
  SSet.yonedaEquiv (coprod.inl ≫ (toLevel n ((disjointBasepoint SSet.{u}).obj Δ[k])).right)

/-- Value.  The map of a simplex takes the simplex `Δ[k]` to it. -/
theorem ofSimplex_fundamental (n : ℕ) {k : ℕ} (x : E.X n _⦋k⦌) :
    (SSet.Spectrum.Hom.app (ofSimplex n x) n).app (op ⦋k⦌) (fundamental n k) = x := by
  have h := congrArg (fun f => coprod.inl ≫ f.right) (toLevel_ofLevel n (E := E)
    (Under.homMk (coprod.desc (SSet.yonedaEquiv.symm x) (E.base n)) (coprod.inr_desc _ _) :
      (disjointBasepoint SSet.{u}).obj Δ[k] ⟶ Under.mk (E.base n)))
  have h' : (coprod.inl ≫ (toLevel n ((disjointBasepoint SSet.{u}).obj Δ[k])).right) ≫
      SSet.Spectrum.Hom.app (ofSimplex n x) n = SSet.yonedaEquiv.symm x :=
    (Category.assoc _ _ _).trans (h.trans (coprod.inl_desc _ _))
  exact (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv h').trans (Equiv.apply_symm_apply _ _))

/-- Property.  Every map of spectra out of the free spectrum on `Δ[k]` with a disjoint base point is
given by a simplex of the level `n`. -/
theorem eq_ofSimplex (n : ℕ) {k : ℕ} (g : (free n).obj ((disjointBasepoint SSet.{u}).obj Δ[k]) ⟶ E) :
    g = ofSimplex n ((SSet.Spectrum.Hom.app g n).app (op ⦋k⦌) (fundamental n k)) := by
  have h : coprod.inl ≫ (toLevel n ((disjointBasepoint SSet.{u}).obj Δ[k]) ≫
      (evaluation n).map g).right =
      SSet.yonedaEquiv.symm ((SSet.Spectrum.Hom.app g n).app (op ⦋k⦌) (fundamental n k)) :=
    (Equiv.eq_symm_apply _).2 (SSet.yonedaEquiv_comp.{u}
      (coprod.inl ≫ (toLevel n ((disjointBasepoint SSet.{u}).obj Δ[k])).right)
      (SSet.Spectrum.Hom.app g n))
  exact (eq_ofLevel n g).trans (congrArg (ofLevel n) (Under.UnderMorphism.ext (coprod.hom_ext
    (h.trans (coprod.inl_desc _ _).symm) ((Under.w (toLevel n _ ≫ (evaluation n).map g)).trans
      (coprod.inr_desc _ _).symm))))

end Published2.FreeSpectrumMapTest
