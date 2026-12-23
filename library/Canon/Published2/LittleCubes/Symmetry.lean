import Canon.InfinityCat.LittleCubesOperad

/-!
# The symmetries of the little cubes

A signed permutation of the coordinates, `t ↦ (± t_σ(1), …, ± t_σ(k))`, is an isometry of the open
cube `(-1, 1)^k`.  Conjugation with it carries rectilinear embeddings of the cube to rectilinear
embeddings, and so acts on the category of operators of the little `k`-cubes and on the ∞-operad
`E_k`.  The reflection of the last coordinate reverses the multiplication of the `E_k`-algebras.

## Main definitions

* `Published2.LittleCubes.conj ε σ`: the conjugate of a rectilinear embedding.
* `Published2.LittleCubes.conjFunctor ε σ`: the action on the simplicial category of operators.
* `Published2.LittleCubes.conjOperad ε σ`: the action on the ∞-operad `E_k`.
-/

open CategoryTheory Simplicial MonoidalCategory InfinityCat

namespace Published2.LittleCubes

variable {k : ℕ}

private theorem mul_self (e : ℤˣ) : ((e : ℤ) : ℝ) * ((e : ℤ) : ℝ) = 1 := by
  exact_mod_cast Int.units_coe_mul_self e

private theorem mul_mem_Ioo (e : ℤˣ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    ((e : ℤ) : ℝ) * x ∈ Set.Ioo (-1 : ℝ) 1 := by
  obtain rfl | rfl := Int.units_eq_one_or e
  · simpa using hx
  · simpa [neg_lt] using hx.symm

variable (ε : Fin k → ℤˣ) (σ : Equiv.Perm (Fin k))

/-- The *conjugate* `g ∘ c ∘ g⁻¹` of a rectilinear embedding `c` of the open cube `(-1, 1)^k` by the
signed permutation `g` of the coordinates, the isometry `t ↦ (ε_i t_{σ i})_i` of the cube: the
rectilinear embedding that scales the coordinate `i` by `a_{σ i}` and translates it by
`ε_i b_{σ i}`, where `a` and `b` are the coefficients of `c`.

See more: lurie-ha p.863 -/
def conj (c : RectEmb k) : RectEmb k :=
  ⟨(fun i => c.scale (σ i), fun i => ((ε i : ℤ) : ℝ) * c.shift (σ i)), fun _ => c.scale_pos _,
    fun x hx i _ => by
      have h := mul_mem_Ioo (ε i) (c.toFun_mem (x := fun j => ((ε (σ.symm j) : ℤ) : ℝ) *
        x (σ.symm j)) (fun j _ => mul_mem_Ioo _ (hx _ trivial)) (σ i) trivial)
      convert h using 1
      simp only [RectEmb.toFun, Equiv.symm_apply_apply]
      linear_combination -(c.scale (σ i) * x i) * mul_self (ε i)⟩

private theorem continuous_conj : Continuous (conj ε σ) := by
  refine Continuous.subtype_mk (Continuous.prodMk (continuous_pi fun i => ?_)
    (continuous_pi fun i => ?_)) _
  · exact (continuous_apply _).comp (continuous_fst.comp continuous_subtype_val)
  · exact continuous_const.mul
      ((continuous_apply _).comp (continuous_snd.comp continuous_subtype_val))

private theorem conj_id : conj ε σ (RectEmb.id k) = RectEmb.id k :=
  RectEmb.ext rfl (funext fun _ => mul_zero _)

private theorem conj_comp (c' c : RectEmb k) :
    conj ε σ (c'.comp c) = (conj ε σ c').comp (conj ε σ c) :=
  RectEmb.ext rfl (funext fun i => by
    simp only [conj, RectEmb.comp, RectEmb.shift, RectEmb.scale]
    ring)

private theorem disjoint_conj {c c' : RectEmb k} (h : Disjoint c.image c'.image) :
    Disjoint (conj ε σ c).image (conj ε σ c').image := by
  have key (b : RectEmb k) (x : Fin k → ℝ) :
      b.toFun (fun j => ((ε (σ.symm j) : ℤ) : ℝ) * x (σ.symm j)) =
        fun j => ((ε (σ.symm j) : ℤ) : ℝ) * (conj ε σ b).toFun x (σ.symm j) := funext fun j => by
    simp only [conj, RectEmb.toFun, RectEmb.shift, RectEmb.scale, Equiv.apply_symm_apply]
    linear_combination -(b.1.2 j) * mul_self (ε (σ.symm j))
  rw [Set.disjoint_left] at h ⊢
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  refine h ⟨_, fun j _ => mul_mem_Ioo (ε (σ.symm j)) (hx (σ.symm j) trivial), rfl⟩
    ⟨_, fun j _ => mul_mem_Ioo (ε (σ.symm j)) (hy (σ.symm j) trivial), ?_⟩
  rw [key, key, hxy]

/-- The conjugate of what a morphism does to one cube. -/
private def conjSlot {n : ℕ} (s : CubeFam.Slot k n) : CubeFam.Slot k n :=
  s.map id fun s => ⟨s.1, conj ε σ s.2⟩

private theorem conjSlot_eq_inr {n : ℕ} {s : CubeFam.Slot k n} {j : Fin n} {c : RectEmb k}
    (h : conjSlot ε σ s = Sum.inr ⟨j, c⟩) : ∃ b, s = Sum.inr ⟨j, b⟩ ∧ conj ε σ b = c := by
  obtain _ | ⟨j', b⟩ := s
  · exact (Sum.inl_ne_inr h).elim
  · cases Sum.inr.inj h
    exact ⟨b, rfl, rfl⟩

private theorem continuous_conjSlot (n : ℕ) :
    Continuous (conjSlot ε σ : CubeFam.Slot k n → CubeFam.Slot k n) :=
  continuous_id.sumMap (continuous_sigma fun _ => continuous_sigmaMk.comp (continuous_conj ε σ))

private theorem conjSlot_comp {m n : ℕ} (g : Fin m → CubeFam.Slot k n) (s : CubeFam.Slot k m) :
    conjSlot ε σ (CubeFam.Slot.comp g s) =
      CubeFam.Slot.comp (fun i => conjSlot ε σ (g i)) (conjSlot ε σ s) := by
  obtain _ | ⟨j, b⟩ := s
  · rfl
  · change conjSlot ε σ (Sum.map _ _ (g j)) = Sum.map _ _ (conjSlot ε σ (g j))
    obtain _ | ⟨j', b'⟩ := g j
    · rfl
    · exact congrArg (fun c => (Sum.inr ⟨j', c⟩ : CubeFam.Slot k n)) (conj_comp ε σ b' b)

/-- The conjugate of a morphism of families of cubes. -/
private def conjHom {m n : ℕ} (f : CubeFam.Hom k m n) : CubeFam.Hom k m n :=
  ⟨fun i => conjSlot ε σ (f.1 i), fun i i' j c c' hii' h h' => by
    obtain ⟨b, hb, rfl⟩ := conjSlot_eq_inr ε σ h
    obtain ⟨b', hb', rfl⟩ := conjSlot_eq_inr ε σ h'
    exact disjoint_conj ε σ (f.2 i i' j b b' hii' hb hb')⟩

private theorem conjHom_id (n : ℕ) : conjHom ε σ (CubeFam.Hom.id k n) = CubeFam.Hom.id k n :=
  Subtype.ext (funext fun i =>
    congrArg (fun c => (Sum.inr ⟨i, c⟩ : CubeFam.Slot k n)) (conj_id ε σ))

private theorem conjHom_comp {l m n : ℕ} (f : CubeFam.Hom k l m) (g : CubeFam.Hom k m n) :
    conjHom ε σ (f.comp g) = (conjHom ε σ f).comp (conjHom ε σ g) :=
  Subtype.ext (funext fun i => conjSlot_comp ε σ g.1 (f.1 i))

private def conjMap (m n : CubeFam k) : TopCat.of (m ⟶ n) ⟶ TopCat.of (m ⟶ n) :=
  TopCat.ofHom ⟨conjHom ε σ, Continuous.subtype_mk (continuous_pi fun i =>
    (continuous_conjSlot ε σ n).comp ((continuous_apply i).comp continuous_subtype_val)) _⟩

private theorem toSSet_map_id {A B : TopCat.{0}} {e : 𝟙_ TopCat.{0} ⟶ A} {f : A ⟶ B}
    {e' : 𝟙_ TopCat.{0} ⟶ B} (h : e ≫ f = e') :
    (Functor.LaxMonoidal.ε TopCat.toSSet.{0} ≫ TopCat.toSSet.map e) ≫ TopCat.toSSet.map f =
      Functor.LaxMonoidal.ε TopCat.toSSet.{0} ≫ TopCat.toSSet.map e' := by
  rw [Category.assoc, ← Functor.map_comp, h]

private theorem toSSet_map_comp {A B C A' B' C' : TopCat.{0}} {c : A ⊗ B ⟶ C} {c' : A' ⊗ B' ⟶ C'}
    {f : A ⟶ A'} {g : B ⟶ B'} {h : C ⟶ C'} (hc : c ≫ h = (f ⊗ₘ g) ≫ c') :
    (Functor.LaxMonoidal.μ TopCat.toSSet.{0} A B ≫ TopCat.toSSet.map c) ≫ TopCat.toSSet.map h =
      (TopCat.toSSet.map f ⊗ₘ TopCat.toSSet.map g) ≫
        Functor.LaxMonoidal.μ TopCat.toSSet.{0} A' B' ≫ TopCat.toSSet.map c' := by
  rw [Functor.LaxMonoidal.μ_natural_assoc, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, hc]

/-- The action of a signed permutation `t ↦ (ε_i t_{σ i})_i` of the coordinates on the simplicial
category of operators of the little `k`-cubes: the simplicial functor that is the identity on
objects and replaces every rectilinear embedding by its conjugate.

See more: lurie-ha p.863
Convention: the simplicial sets of morphisms are the singular complexes of the spaces of morphisms of the topological operad. -/
noncomputable def conjFunctor : EnrichedFunctor SSet.{0} (CubeFam k) (CubeFam k) where
  obj n := n
  map m n := TopCat.toSSet.map (conjMap ε σ m n)
  map_id n := by
    refine toSSet_map_id (f := conjMap ε σ n n) ?_
    ext x
    exact conjHom_id ε σ n
  map_comp l m n := by
    refine toSSet_map_comp (f := conjMap ε σ l m) (g := conjMap ε σ m n) (h := conjMap ε σ l n) ?_
    ext x
    exact conjHom_comp ε σ x.1 x.2

/-- The action of a signed permutation `t ↦ (ε_i t_{σ i})_i` of the coordinates on the ∞-operad
`E_k` of little `k`-cubes, the map that its action on the simplicial category of operators induces
on homotopy coherent nerves.  For the reflection of the last coordinate it is the involution `rev`.

See more: lurie-ha p.863 -/
noncomputable def conjOperad : LittleCubesOperad k ⟶ LittleCubesOperad k where
  app _ := ↾fun s => s.comp SSet (conjFunctor ε σ)
  naturality _ _ _ := rfl

end Published2.LittleCubes
