import Canon.Other.Proofs.LinkHomology.BarNatan.Dotted

/-!
# Bar-Natan's category of cobordisms modulo the sphere, torus and four tube relations

The relations S, T and 4Tu of §4.1.2 of Bar-Natan's paper on tangles and cobordisms, and its
category `Cob³/l` of linear combinations of cobordisms without dots modulo them. It sits inside
the linear category of all abstract cobordisms modulo the same relations, as the span of the
cobordisms without dots.
-/

namespace Canon.BarNatan

open CategoryTheory Cobordism

variable (k : Type*) [CommRing k] {n : ℕ}

/-- The relations S, T and 4Tu: a sphere vanishes, a torus is two, and of the tubes between four
discs, `1` to `2` and `3` to `4` sum to the same as `1` to `3` and `2` to `4`.



-/
noncomputable def localRelations : Set (LocalPicture k) :=
  {⟨0, Finsupp.single (closedSurface 0 0) 1⟩,
    ⟨0, Finsupp.single (closedSurface 1 0) 1 - Finsupp.single (Cobordism.id Smoothing.empty) 2⟩,
    ⟨4, Finsupp.single (tube 0 1 (by decide)) 1 + Finsupp.single (tube 2 3 (by decide)) 1 -
      Finsupp.single (tube 0 2 (by decide)) 1 - Finsupp.single (tube 1 3 (by decide)) 1⟩}

namespace Cobordism

/-- No component carries a dot. -/
def IsUndotted {S T : Smoothing n} (f : Cobordism S T) : Prop :=
  ∀ p ∈ f.components, p.dots = 0

theorem isUndotted_id (S : Smoothing n) : (Cobordism.id S).IsUndotted := by
  intro p hp
  rw [id_components, idComponents, Multiset.mem_add] at hp
  rcases hp with hp | hp <;> obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hp <;> rfl

theorem IsUndotted.comp {S T U : Smoothing n} {f : Cobordism S T} {g : Cobordism T U}
    (hf : f.IsUndotted) (hg : g.IsUndotted) : (f.comp g).IsUndotted := by
  intro p hp
  obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hp
  obtain ⟨P, hP, rfl, -, -⟩ := exists_pieces_of_mem_amalgamate hQ
  rw [ComponentData.comap_dots, dots_sum]
  refine Multiset.sum_eq_zero fun d hd => ?_
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hd
  rcases Multiset.mem_add.1 (Multiset.mem_of_le hP hx) with hx | hx <;>
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
  exacts [hf y hy, hg y hy]

end Cobordism

/-- The combinations of undotted cobordisms, modulo S, T and 4Tu. -/
noncomputable def undottedHom (S T : Smoothing n) :
    Submodule k (LocalHom (localRelations k) S T) :=
  Submodule.span k (localClass (localRelations k) '' {f : Cobordism S T | f.IsUndotted})

variable {k} in
theorem localClass_mem_undottedHom {S T : Smoothing n} {f : Cobordism S T} (hf : f.IsUndotted) :
    localClass (localRelations k) f ∈ undottedHom k S T :=
  Submodule.subset_span ⟨f, hf, rfl⟩

variable {k} in
theorem localComp_mem_undottedHom {S T U : Smoothing n} {x : LocalHom (localRelations k) S T}
    {y : LocalHom (localRelations k) T U} (hx : x ∈ undottedHom k S T)
    (hy : y ∈ undottedHom k T U) : localComp x y ∈ undottedHom k S U := by
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb => by rw [map_add, LinearMap.add_apply]; exact add_mem ha hb)
    (fun c a _ ha => by rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c ha) hx
  rintro _ ⟨f, hf, rfl⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun c a _ ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) hy
  rintro _ ⟨g, hg, rfl⟩
  rw [localComp_localClass]
  exact localClass_mem_undottedHom (hf.comp hg)

/-- The objects of Bar-Natan's category `Cob³/l` of cobordisms between smoothings with `n` ends
modulo S, T and 4Tu over `k`: smoothings. The category on them is `UndottedCob.category`.



-/
structure UndottedCob (k : Type*) [CommRing k] (n : ℕ) where
  /-- The smoothing underlying an object. -/
  smoothing : Smoothing n

namespace UndottedCob

variable {k}

/-- The category `Cob³/l`: a morphism is a linear combination of cobordisms without dots modulo
the gluings of S, T and 4Tu, and composition is stacking.



-/
noncomputable instance category (n : ℕ) : Category (UndottedCob k n) where
  Hom X Y := undottedHom k X.smoothing Y.smoothing
  id X := ⟨localClass _ (Cobordism.id X.smoothing), localClass_mem_undottedHom (isUndotted_id _)⟩
  comp x y := ⟨localComp x.1 y.1, localComp_mem_undottedHom x.2 y.2⟩
  id_comp x := Subtype.ext (id_localComp x.1)
  comp_id x := Subtype.ext (localComp_id x.1)
  assoc x y z := Subtype.ext (localComp_assoc x.1 y.1 z.1)

noncomputable instance (X Y : UndottedCob k n) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (undottedHom k X.smoothing Y.smoothing))

noncomputable instance (X Y : UndottedCob k n) : Module k (X ⟶ Y) :=
  inferInstanceAs (Module k (undottedHom k X.smoothing Y.smoothing))

noncomputable instance : Preadditive (UndottedCob k n) where
  add_comp _ _ _ x x' y := Subtype.ext (LinearMap.map_add₂ localComp x.1 x'.1 y.1)
  comp_add _ _ _ x y y' := Subtype.ext (map_add (localComp x.1) y.1 y'.1)

noncomputable instance : Linear k (UndottedCob k n) where
  smul_comp _ _ _ c x y := Subtype.ext (LinearMap.map_smul₂ localComp c x.1 y.1)
  comp_smul _ _ _ x c y := Subtype.ext (map_smul (localComp x.1) c y.1)

/-- The morphism of `UndottedCob k n` given by a cobordism without dots: its class.

-/
noncomputable def ofCobordism {X Y : UndottedCob k n} (f : Cobordism X.smoothing Y.smoothing)
    (hf : f.IsUndotted) : X ⟶ Y :=
  ⟨localClass _ f, localClass_mem_undottedHom hf⟩

theorem ofCobordism_comp {X Y Z : UndottedCob k n} (f : Cobordism X.smoothing Y.smoothing)
    (g : Cobordism Y.smoothing Z.smoothing) (hf : f.IsUndotted) (hg : g.IsUndotted) :
    ofCobordism f hf ≫ ofCobordism g hg = (ofCobordism (f.comp g) (hf.comp hg) : X ⟶ Z) :=
  Subtype.ext (localComp_localClass f g)

end UndottedCob

end Canon.BarNatan
