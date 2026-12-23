import Canon.Topology.VectorBundle.GComplex.Sum

/-!
# The semigroup `L_G(X, A)` of complexes of `G`-vector bundles with compact support

For a subset `A` of a `G`-space `X`, the isomorphism classes of the complexes of `G`-vector
bundles on `X` whose support is compact and does not meet `A` form a semigroup under the direct
sum of complexes.
-/

open Bundle

namespace Topology

universe u v w

namespace GVectorBundle

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type v}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The composite of two homomorphisms of `G`-vector bundles is a homomorphism. -/
theorem Hom.exists_toFun_eq_comp {E F H : GVectorBundle.{u, v, w} G X} (f : E.Hom F)
    (k : F.Hom H) : ∃ c : E.Hom H, ∀ z, c.toFun z = k.toFun (f.toFun z) :=
  ⟨⟨fun z => k.toFun (f.toFun z), k.continuous_toFun.comp f.continuous_toFun,
    fun g z => by rw [f.toFun_smul, k.toFun_smul], fun x => by
      obtain ⟨L, hL⟩ := f.exists_linearMap_mk x
      obtain ⟨L', hL'⟩ := k.exists_linearMap_mk x
      exact ⟨L' ∘ₗ L, fun v => by rw [hL, hL', LinearMap.comp_apply]⟩⟩, fun _ => rfl⟩

end GVectorBundle

namespace GComplex

open GVectorBundle

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type v}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The composite of two morphisms of complexes is a morphism of complexes. -/
theorem Hom.exists_toFun_eq_comp {E F H : GComplex.{u, v, w} G X} (f : E.Hom F) (k : F.Hom H) :
    ∃ c : E.Hom H, ∀ i z, (c.f i).toFun z = (k.f i).toFun ((f.f i).toFun z) := by
  choose c hc using fun i => (f.f i).exists_toFun_eq_comp (k.f i)
  exact ⟨⟨c, fun i z => by rw [hc, hc, f.comm, k.comm]⟩, hc⟩

/-- Two complexes are isomorphic if there are morphisms of complexes `f : E^• → F^•` and
`f' : F^• → E^•` such that `f' ∘ f` and `f ∘ f'` are the identity maps. -/
def Isomorphic (E F : GComplex.{u, v, w} G X) : Prop :=
  ∃ (f : E.Hom F) (f' : F.Hom E), (∀ i z, (f'.f i).toFun ((f.f i).toFun z) = z) ∧
    ∀ i z, (f.f i).toFun ((f'.f i).toFun z) = z

namespace Isomorphic

variable {E E' E'' F F' : GComplex.{u, v, w} G X}

/-- Every complex is isomorphic to itself. -/
theorem refl (E : GComplex.{u, v, w} G X) : E.Isomorphic E :=
  ⟨⟨fun _ => ⟨fun z => z, continuous_id, fun _ _ => rfl, fun _ => ⟨LinearMap.id, fun _ => rfl⟩⟩,
      fun _ _ => rfl⟩,
    ⟨fun _ => ⟨fun z => z, continuous_id, fun _ _ => rfl, fun _ => ⟨LinearMap.id, fun _ => rfl⟩⟩,
      fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Being isomorphic is a symmetric relation. -/
theorem symm (h : E.Isomorphic F) : F.Isomorphic E := by
  obtain ⟨f, f', h₁, h₂⟩ := h
  exact ⟨f', f, h₂, h₁⟩

/-- Being isomorphic is a transitive relation. -/
theorem trans (h : E.Isomorphic E') (h' : E'.Isomorphic E'') : E.Isomorphic E'' := by
  obtain ⟨f, f', h₁, h₂⟩ := h
  obtain ⟨k, k', h₃, h₄⟩ := h'
  obtain ⟨c, hc⟩ := f.exists_toFun_eq_comp k
  obtain ⟨c', hc'⟩ := k'.exists_toFun_eq_comp f'
  exact ⟨c, c', fun i z => by rw [hc, hc', h₃, h₁], fun i z => by rw [hc', hc, h₂, h₄]⟩

/-- If the fibres of a complex over `x` form an exact complex, so do those of an isomorphic
complex. -/
theorem isExactAt (h : E.Isomorphic F) {x : X} (hx : E.IsExactAt x) : F.IsExactAt x := by
  obtain ⟨f, f', -, h₂⟩ := h
  rw [isExactAt_iff_exists] at hx ⊢
  intro i z hz hd
  obtain ⟨y, hy, hyz⟩ := hx i ((f'.f (i + 1)).toFun z)
    (((f'.f (i + 1)).proj_toFun_self z).trans hz) (by
      rw [← f'.comm, hd, Hom.toFun_zero, Hom.proj_toFun_self])
  refine ⟨(f.f i).toFun y, ((f.f i).proj_toFun_self y).trans hy, ?_⟩
  rw [← f.comm, hyz, h₂]

/-- Isomorphic complexes have the same support. -/
theorem support_eq (h : E.Isomorphic F) : E.support = F.support :=
  Set.ext fun _ => not_congr ⟨h.isExactAt, h.symm.isExactAt⟩

/-- Direct sums of isomorphic complexes are isomorphic. -/
theorem sum (h : E.Isomorphic E') (h' : F.Isomorphic F') :
    (E.sum F).Isomorphic (E'.sum F') := by
  obtain ⟨f, f', h₁, h₂⟩ := h
  obtain ⟨k, k', h₃, h₄⟩ := h'
  refine ⟨f.sum k, f'.sum k', fun i z => ?_, fun i z => ?_⟩
  · exact sum_ext (z := Hom.sumFun (f'.f i) (k'.f i) (Hom.sumFun (f.f i) (k.f i) z))
      (h₁ i (sumFst z)) (((Hom.sumSnd_sumFun _ _ _).trans
        (congrArg (k'.f i).toFun (Hom.sumSnd_sumFun _ _ z))).trans (h₃ i (sumSnd z)))
  · exact sum_ext (z := Hom.sumFun (f.f i) (k.f i) (Hom.sumFun (f'.f i) (k'.f i) z))
      (h₂ i (sumFst z)) (((Hom.sumSnd_sumFun _ _ _).trans
        (congrArg (k.f i).toFun (Hom.sumSnd_sumFun _ _ z))).trans (h₄ i (sumSnd z)))

/-- The direct sum of complexes is associative up to isomorphism. -/
theorem sum_assoc (E F H : GComplex.{u, v, w} G X) :
    ((E.sum F).sum H).Isomorphic (E.sum (F.sum H)) := by
  refine ⟨⟨fun i => sumAssoc (E.obj i) (F.obj i) (H.obj i), fun i z => ?_⟩,
    ⟨fun i => sumAssocSymm (E.obj i) (F.obj i) (H.obj i), fun i z => ?_⟩,
    fun _ _ => rfl, fun _ _ => rfl⟩
  · have h₂ : (sumSnd (sumFst (Hom.sumFun ((E.sum F).d i) (H.d i) z)) :
        TotalSpace ℂ (F.obj (i + 1)).Fiber) = (F.d i).toFun (sumSnd (sumFst z)) :=
      Hom.sumSnd_sumFun (E.d i) (F.d i) (sumFst z)
    have h₃ : (sumSnd (Hom.sumFun ((E.sum F).d i) (H.d i) z) :
        TotalSpace ℂ (H.obj (i + 1)).Fiber) = (H.d i).toFun (sumSnd z) :=
      Hom.sumSnd_sumFun ((E.sum F).d i) (H.d i) z
    have h := Hom.sumSnd_sumFun (E.d i) ((F.sum H).d i)
      ((sumAssoc (E.obj i) (F.obj i) (H.obj i)).toFun z)
    refine sum_ext rfl (sum_ext ?_ ?_)
    · exact h₂.trans (congrArg sumFst h).symm
    · exact h₃.trans ((congrArg sumSnd h).trans (Hom.sumSnd_sumFun (F.d i) (H.d i) _)).symm
  · have h := Hom.sumSnd_sumFun (E.d i) ((F.sum H).d i) z
    have h₂ : (sumSnd (sumFst (Hom.sumFun ((E.sum F).d i) (H.d i)
        ((sumAssocSymm (E.obj i) (F.obj i) (H.obj i)).toFun z))) :
        TotalSpace ℂ (F.obj (i + 1)).Fiber) = (F.d i).toFun (sumFst (sumSnd z)) :=
      Hom.sumSnd_sumFun (E.d i) (F.d i)
        (sumFst ((sumAssocSymm (E.obj i) (F.obj i) (H.obj i)).toFun z))
    have h₃ : (sumSnd (Hom.sumFun ((E.sum F).d i) (H.d i)
        ((sumAssocSymm (E.obj i) (F.obj i) (H.obj i)).toFun z)) :
        TotalSpace ℂ (H.obj (i + 1)).Fiber) = (H.d i).toFun (sumSnd (sumSnd z)) :=
      Hom.sumSnd_sumFun ((E.sum F).d i) (H.d i) _
    refine sum_ext (sum_ext rfl ?_) ?_
    · exact (congrArg sumFst h).trans h₂.symm
    · exact ((congrArg sumSnd h).trans (Hom.sumSnd_sumFun (F.d i) (H.d i) (sumSnd z))).trans h₃.symm

end Isomorphic

/-- The support of the complex `E^•` is compact and contained in `X − A`. -/
def HasCompactSupportOff (E : GComplex.{u, v, w} G X) (A : Set X) : Prop :=
  IsCompact E.support ∧ E.support ⊆ Aᶜ

/-- The support of a direct sum of two complexes with compact supports contained in `X − A` is
compact and contained in `X − A`. -/
theorem HasCompactSupportOff.sum {E F : GComplex.{u, v, w} G X} {A : Set X}
    (h : E.HasCompactSupportOff A) (h' : F.HasCompactSupportOff A) :
    (E.sum F).HasCompactSupportOff A := by
  unfold HasCompactSupportOff
  rw [support_sum]
  exact ⟨h.1.union h'.1, Set.union_subset h.2 h'.2⟩

variable (G X) in
/-- The relation of being isomorphic, on the complexes of `G`-vector bundles on `X` whose
support is compact and contained in `X − A`. -/
def withSupportSetoid (A : Set X) :
    Setoid {E : GComplex.{u, v, w} G X // E.HasCompactSupportOff A} where
  r E F := E.1.Isomorphic F.1
  iseqv := ⟨fun E => .refl E.1, fun h => h.symm, fun h h' => h.trans h'⟩

variable (G X) in
/-- The set `L_G(X, A)` of the isomorphism classes of the complexes of `G`-vector bundles
on `X` whose support is compact and contained in `X − A`. -/
def WithSupport (A : Set X) : Type max u v (w + 1) :=
  Quotient (withSupportSetoid.{u, v, w} G X A)

namespace WithSupport

variable {A : Set X}

/-- The class in `L_G(X, A)` of a complex whose support is compact and contained in
`X − A`. -/
def mk (E : GComplex.{u, v, w} G X) (h : E.HasCompactSupportOff A) :
    WithSupport.{u, v, w} G X A :=
  Quotient.mk _ ⟨E, h⟩

/-- `L_G(X, A)`: the isomorphism classes of the complexes of `G`-vector bundles on a `G`-space `X`
whose support is compact and contained in `X − A` form a semigroup under the direct sum of
complexes, `(E^• ⊕ F^•)^i = E^i ⊕ F^i` with the differential `d ⊕ d`. Two complexes are
isomorphic if there are morphisms of complexes between them, in the two directions, that are
inverse to each other.

In the source `X` is locally compact and `A` is a closed `G`-subspace of `X`; the definition is
made here for every `G`-space `X` and every subset `A`.

See more: segal-equivariant-k-theory p.11 -/
instance instAddSemigroup : AddSemigroup (WithSupport.{u, v, w} G X A) where
  add := Quotient.map₂ (sa := withSupportSetoid G X A) (sb := withSupportSetoid G X A)
    (sc := withSupportSetoid G X A) (fun E F => ⟨E.1.sum F.1, E.2.sum F.2⟩)
    fun _ _ h _ _ h' => h.sum h'
  add_assoc := by
    rintro ⟨E⟩ ⟨F⟩ ⟨H⟩
    exact Quotient.sound (Isomorphic.sum_assoc E.1 F.1 H.1)

end WithSupport

end GComplex

end Topology
