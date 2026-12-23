import Canon.Other.Proofs.Manifold.Surface.IdealTriangulation

/-!
# The modular groupoid of an open surface

Marked embedded three-valent fat graphs are handled as their dual indexed ideal triangulations. An
arrow of the modular groupoid is a pair of these up to isotopy and the diagonal action of the
mapping class group, and a flip exchanges one diagonal, with any numbering of the new edges.
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Canon

variable {S : MarkedSurface}

namespace IdealTriangulation

/-- `IsImage f T U`: the orientation preserving diffeomorphism `f` of the surface, preserving the
marked points, followed by an isotopy relative to the marked points, carries the edge with each
index of `T` onto the edge of `U` with the same index. So the mapping class of `f` takes the
marked embedded graph of `T` to that of `U`.


-/
def IsImage (f : S.Iso S) (T U : IdealTriangulation S) : Prop :=
  ∃ (h : T.numEdges = U.numEdges) (φ : S.carrier ≃ₜ S.carrier),
    MarkedSurface.IsIsotopicToId φ ∧
      ∀ i, φ '' (f.toDiffeomorph '' (T.edge i).inner) = (U.edge (Fin.cast h i)).inner

lemma IsImage.refl (T : IdealTriangulation S) : IsImage (.refl S) T T :=
  ⟨rfl, Homeomorph.refl _, .refl, fun i => by simp [MarkedSurface.Iso.refl]⟩

lemma IsImage.trans {f g : S.Iso S} {T U V : IdealTriangulation S} (hf : IsImage f T U)
    (hg : IsImage g U V) : IsImage (f.trans g) T V := by
  obtain ⟨h, φ, hφ, e⟩ := hf
  obtain ⟨h', ψ, hψ, e'⟩ := hg
  set G := g.toDiffeomorph.toHomeomorph
  refine ⟨h.trans h', ((G.symm.trans φ).trans G).trans ψ,
    (hφ.conj g.image_marked).trans hψ, fun i => ?_⟩
  have e'' := e' (Fin.cast h i)
  rw [← e i, Fin.cast_cast] at e''
  rw [← e'']
  simp only [MarkedSurface.Iso.trans, Diffeomorph.coe_trans, Set.image_image, Function.comp_apply,
    Homeomorph.trans_apply]
  simp [G]

lemma IsImage.symm {f : S.Iso S} {T U : IdealTriangulation S} (hf : IsImage f T U) :
    IsImage f.symm U T := by
  obtain ⟨h, φ, hφ, e⟩ := hf
  set G := f.toDiffeomorph.toHomeomorph
  refine ⟨h.symm, (G.trans φ.symm).trans G.symm, ?_, fun i => ?_⟩
  · have hG : G.symm '' (S.marked : Set S.carrier) = S.marked := f.symm.image_marked
    simpa [Homeomorph.symm_symm] using hφ.symm.conj hG
  have e' := e (Fin.cast h.symm i)
  rw [Fin.cast_cast, Fin.cast_eq_self] at e'
  rw [← e']
  simp [G, MarkedSurface.Iso.symm, Set.image_image]

/-- `IsMarkedFlip T U a π`: the marked embedded graph dual to `U` is obtained from the one dual to
`T` by the flip in the edge `a`, with the numbering of the new edges recorded by `π`. Up to one
isotopy relative to the marked points each edge `j ≠ a` of the triangulation `T` is the edge `π j`
of `U`, and the edge `π a` of `U` is not isotopic to the edge `a` of `T`.


-/
def IsMarkedFlip (T U : IdealTriangulation S) (a : Fin T.numEdges)
    (π : Fin T.numEdges ≃ Fin U.numEdges) : Prop :=
  ¬(T.edge a).IsIsotopic (U.edge (π a)) ∧
    ∃ φ : S.carrier ≃ₜ S.carrier, MarkedSurface.IsIsotopicToId φ ∧
      ∀ j, j ≠ a → φ '' (T.edge j).inner = (U.edge (π j)).inner

end IdealTriangulation

open IdealTriangulation

variable (S) in
/-- Pairs of indexed ideal triangulations up to isotopy and the diagonal action of orientation
preserving diffeomorphisms that preserve the marked points. -/
def graphPairSetoid : Setoid (IdealTriangulation S × IdealTriangulation S) where
  r p q := ∃ f : S.Iso S, IsImage f p.1 q.1 ∧ IsImage f p.2 q.2
  iseqv :=
    { refl := fun p => ⟨.refl S, .refl p.1, .refl p.2⟩
      symm := fun ⟨f, h₁, h₂⟩ => ⟨f.symm, h₁.symm, h₂.symm⟩
      trans := fun ⟨f, h₁, h₂⟩ ⟨g, h₁', h₂'⟩ => ⟨f.trans g, h₁.trans h₁', h₂.trans h₂'⟩ }

variable (S) in
/-- A morphism of the modular groupoid of a surface: a pair of marked embedded three-valent fat
graphs up to isotopy, modulo the diagonal action of the mapping class group.


-/
def ModularMorphism : Type := Quotient (graphPairSetoid S)

namespace ModularMorphism

/-- The morphism given by a pair of marked embedded graphs, from the first to the second.

-/
def mk (T U : IdealTriangulation S) : ModularMorphism S := Quotient.mk _ (T, U)

/-- `h` is a composite of `f` and `g`: for some three marked embedded graphs `T`, `U`, `V`, the
morphism `f` is the class of `(T, U)`, `g` that of `(U, V)` and `h` that of `(T, V)`.


-/
def IsComposite (f g h : ModularMorphism S) : Prop :=
  ∃ T U V, f = mk T U ∧ g = mk U V ∧ h = mk T V

/-- `h` is a product of a list of morphisms, composed in the order of the list: an identity for
the empty list, and otherwise a composite of the first morphism with a product of the others. -/
def IsProduct : List (ModularMorphism S) → ModularMorphism S → Prop
  | [], h => ∃ T, h = mk T T
  | f :: l, h => ∃ g, IsProduct l g ∧ IsComposite f g h

/-- The product of a list of composable morphisms is `h`: it is a product of them, and every
product of them equals it.


-/
def ProductEq (l : List (ModularMorphism S)) (h : ModularMorphism S) : Prop :=
  IsProduct l h ∧ ∀ h', IsProduct l h' → h' = h

end ModularMorphism

end Canon
