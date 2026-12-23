import Canon.FactorizationHomology.SurfaceDisks

/-!
# Finite families of surfaces

The surfaces with their embeddings form a topological category, which is symmetric monoidal under
disjoint union. Its category of operators has the finite families of surfaces as objects. The
disjoint unions of disks, and the families of such unions, are full subcategories.

## Main definitions

* `Published2.SurfaceFamily s`: the category of finite families of framed or oriented surfaces.
* `Published2.DiskSurface s b`: the category of finite disjoint unions of disks.
* `Published2.DiskFamily s b`: the category of finite families of such unions.
-/

universe u

open CategoryTheory FactorizationHomology

noncomputable section

namespace Published2

/-- The category of finite families of surfaces, the category of operators of the symmetric
monoidal category of surfaces, embeddings and disjoint unions. A morphism from `(M_i)` to `(N_j)`
discards some of the surfaces `M_i` and embeds each of the others in one of the surfaces `N_j`,
those that go to the same `N_j` with disjoint images. The surfaces and the embeddings are framed
when `s` is `true` and oriented when `s` is `false`.

See more: lurie-ha p.165 ; lurie-ha p.173
See more: bzbj-integrating-quantum-groups p.16
Convention: the morphisms form spaces, with the compact-open topology; the surfaces may have boundaries and corners. -/
def SurfaceFamily (s : Bool) : Type (u + 1) :=
  InfinityCat.OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp s)
deriving Category.{u}, SimplicialCategory

/-- The surfaces and their embeddings form a topological category: the embeddings of one surface in
another form a space, with the compact-open topology. -/
instance (s : Bool) : EnrichedOrdinaryCategory TopCat.{u} (Surface.{u} s) where
  Hom M N := TopCat.of (M ⟶ N)
  id M := TopCat.ofHom ⟨fun _ => 𝟙 M, continuous_const⟩
  comp M N P := TopCat.ofHom ⟨fun p => p.1 ≫ p.2, Surface.continuous_comp s M N P⟩
  id_comp M N := by ext f; exact Category.id_comp (f : M ⟶ N)
  comp_id M N := by ext f; exact Category.comp_id (f : M ⟶ N)
  assoc M N P Q := by ext f; exact Category.assoc (f.1 : M ⟶ N) f.2.1 f.2.2
  homEquiv {M N} :=
    { toFun f := TopCat.ofHom ⟨fun _ => f, continuous_const⟩
      invFun g := g PUnit.unit
      left_inv _ := rfl
      right_inv g := by ext; rfl }
  homEquiv_id _ := rfl
  homEquiv_comp _ _ := rfl

/-- The topological category of finite disjoint unions of disks: the full subcategory of the
surfaces that are disjoint unions of finitely many copies of the plane `ℝ²`, with the spaces of all
embeddings between them. When `b` is `true` copies of the half-plane and of the quadrant are allowed
too. The disks and the embeddings are framed when `s` is `true` and oriented when `s` is `false`.

See more: bzbj-integrating-quantum-groups p.16 -/
def DiskSurface (s b : Bool) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun M : Surface.{u} s => M.IsDiskUnion b
deriving Category.{u}, EnrichedOrdinaryCategory TopCat.{u}

/-- The surface that a disjoint union of disks is. -/
abbrev DiskSurface.toSurface {s b : Bool} (M : DiskSurface.{u} s b) : Surface.{u} s :=
  M.obj

/-- The category of finite families of disjoint unions of disks, the category of operators of the
symmetric monoidal category `DiskSurface s b` under disjoint union: the full subcategory of
`SurfaceFamily s` on the families all of whose members are finite disjoint unions of disks, with the
same spaces of morphisms.

See more: lurie-ha p.165 ; lurie-ha p.173
See more: bzbj-integrating-quantum-groups p.16 -/
def DiskFamily (s b : Bool) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun X : SurfaceFamily.{u} s => ∀ i, (X.2 i).IsDiskUnion b
deriving Category.{u}, SimplicialCategory

/-- The family of surfaces that a family of disjoint unions of disks is. -/
abbrev DiskFamily.toFamily {s b : Bool} (X : DiskFamily.{u} s b) : SurfaceFamily.{u} s :=
  X.obj

end Published2

end
