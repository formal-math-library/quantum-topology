/-
The operators of extended mapping classes on the spaces of surfaces with banded points.
-/
import Canon.WRT.BandedPoints
import Canon.Bordism.ExtendedSurfaceMappingClassGroup

/-!
# The action of the extended mapping class group on `V_p`

An orientation-preserving diffeomorphism `f` of a surface which carries its coloured banded points
onto such points of the same colour, keeping their directions, with an integer `n`, has its mapping
cylinder with the weight `n` and with the strands over the points.  Gluing it to the 3-manifolds
with boundary the surface gives the operator `ρ_p` of the extended mapping class `(f, n)` on `V_p`.

## Main definitions

* `WRT.BandedPoints.IsPreserved P f`: `f` permutes the banded points, with their colours and
  directions.
* `WRT.PointStateSpace.IsMappingClassOperator p A P f hf n T`: `f` preserves the banded points and
  the linear map `T` is the operator of the extended mapping class given by `f` and `n`.
* `WRT.PointStateSpace.IsQuantumRepresentation p A S ρ`: the homomorphism `ρ` is the
  representation `ρ_p` of the extended mapping class group of a surface without points.
* `StatementNotions.RibbonExtendedClass.instGroup`: on `StatementNotions.RibbonExtendedClass P` the
  extended mapping class group of a surface with banded points, a central extension of its ribbon
  mapping class group (diffeomorphisms preserving the points, up to isotopy through such ones).
* `StatementNotions.IsRibbonQuantumRepresentation p A P ρ`: the representation `ρ_p` of that group;
  with no banded points it is `WRT.PointStateSpace.IsQuantumRepresentation`.
-/

open scoped Manifold ContDiff
open BordismB Set

noncomputable section

namespace WRT

variable {S : ExtendedSurface}

/-- The diffeomorphism `f` of the surface preserves the coloured banded points: it carries the
interval of each point onto the interval of a point of the same colour, the first end to the
first end, by a permutation of the points.  So it preserves the directions of the intervals; their
parametrisations need not be kept.

See more: gmw-integral-bases-tqft p.11 -/
def BandedPoints.IsPreserved (P : BandedPoints S)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier) : Prop :=
  ∃ σ : Equiv.Perm (Fin P.count), (∀ i, P.colour (σ i) = P.colour i) ∧
    ∀ i, f '' (P.interval i '' Icc (-1) 1) = P.interval (σ i) '' Icc (-1) 1 ∧
      f (P.interval i (-1)) = P.interval (σ i) (-1)

/-- The straight strands `[0, 1] × cables` in the cylinder over the surface. -/
def BandedPoints.strands (P : BandedPoints S) : Set (BordismB.cylinder S.surface).carrier :=
  {q | (cylinderDiffeomorph S.surface q).2 ∈ P.cableSet}

/-- A smooth profile on the segment which is `1` up to the height `1/3` and `0` from the height
`2/3` on. -/
def BandedPoints.slideTime (t : ℝ) : ℝ :=
  Real.smoothTransition (Real.smoothTransition (Real.smoothTransition (2 - 3 * t)))

/-- The strands `[0, 1] × points` of the mapping cylinder of `f`, in the cylinder over the
surface, whose incoming end is read through `f`: in the band over each interval they are parallel,
near the incoming end at the images of the cables under `f`, near the outgoing end at the cables.
They are the straight strands when `f` keeps the parametrisations. -/
def BandedPoints.slidStrands (P : BandedPoints S) (f : S.surface.carrier → S.surface.carrier) :
    Set (BordismB.cylinder S.surface).carrier :=
  {q | ∃ i i' : Fin P.count, ∃ k : Fin (P.colour i), ∃ u ∈ Icc (-1 : ℝ) 1, ∃ a ∈ Icc (-1 : ℝ) 1,
    f (P.interval i (Skein.cableStrand _ k u)) = P.interval i' a ∧
    (cylinderDiffeomorph S.surface q).2 = P.interval i'
      (Skein.cableStrand _ k u + slideTime (cylinderDiffeomorph S.surface q).1 *
        (a - Skein.cableStrand _ k u))}

namespace PointStateSpace

/-- The linear map `T` of `V_p` is the operator `ρ_p` of the extended mapping class `(f, n)` of
the surface with banded points: `f` preserves the coloured banded points, and `T` sends the vector
of a 3-manifold `M` with its tangle to the vector of every gluing of `M` with the mapping cylinder
of `f` of weight `n`, with the strands over the banded points added to the tangle.  A
diffeomorphism which does not preserve the points has no operator.

See more: gmw-integral-bases-tqft p.11
See more: koberda-santharoubane-quotients-surface-groups-homology p.7
See more: koberda-santharoubane-quotients-surface-groups-homology p.8
Convention: diffeomorphisms stand for homeomorphisms; `f` acts on the left, the boundary point `x` becoming `f x` (KS's cylinder of `f⁻¹`, read from the other end). -/
def IsMappingClassOperator (p : ℕ) (A : ℂˣ) (P : BandedPoints S)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hf : S.surface.orientation.Preserves S.surface.orientation f) (n : ℤ)
    (T : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A P) : Prop :=
  P.IsPreserved f ∧ ∀ (F : PointFilling P) (X : ExtendedBordismB F.1.1 S)
    (LX : Set X.toBordismB.carrier) (hLX : P.IsTangle X.toBordismB.outCollar LX)
    (j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier)
    (j₂ : (BordismB.cylinder S.surface).carrier → X.toBordismB.carrier),
    F.2.1.IsGluing { ExtendedBordismB.mappingCylinder f hf with weight := n } X j₁ j₂ →
    LX = j₁ '' F.2.2.1 ∪ j₂ '' P.slidStrands f →
    T (mk p A F) = mk p A (⟨F.1, X, LX, hLX⟩ : PointFilling P)

/-- The homomorphism `ρ` is the **quantum representation** `ρ_p` of the extended mapping class
group of the extended surface `S` without banded points: the pair of the class of a diffeomorphism
`f` and an integer `n` acts as the operator of the mapping cylinder of `f` of weight `n`.

See more: gmw-integral-bases-tqft p.11
See more: koberda-santharoubane-quotients-surface-groups-homology p.8
Convention: the special setting of no banded points; with points: `StatementNotions.IsRibbonQuantumRepresentation`; in the group `BordismB.ExtendedSurface.extendedMappingClassGroup`, by diffeomorphisms up to isotopy, weights add up as for glued mapping cylinders; every representative gives the same operator. -/
def IsQuantumRepresentation (p : ℕ) (A : ℂˣ) (S : ExtendedSurface)
    (ρ : S.extendedMappingClassGroup →*
      (PointStateSpace p A (BandedPoints.empty S) ≃ₗ[ℂ]
        PointStateSpace p A (BandedPoints.empty S))) : Prop :=
  ∀ (f : ClosedOrientedManifold.OrientedDiffeo S.surface S.surface) (n : ℤ),
    IsMappingClassOperator p A (BandedPoints.empty S) f.1 f.2 n
      (ρ (ClosedOrientedManifold.IsotopyClass.mk f, n)).toLinearMap

end PointStateSpace

end WRT

/-! ### The ribbon mapping class group of a surface with banded points -/

namespace StatementNotions

open WRT BordismB.ClosedOrientedManifold

variable {S : ExtendedSurface} {P : BandedPoints S}

/-- The orientation-preserving diffeomorphisms of the surface which preserve the coloured banded
points. -/
def PreservingDiffeo (P : BandedPoints S) : Type :=
  {f : OrientedDiffeo S.surface S.surface // P.IsPreserved f.1}

namespace PreservingDiffeo

/-- The identity preserves the banded points. -/
theorem isPreserved_refl (P : BandedPoints S) :
    P.IsPreserved (OrientedDiffeo.refl S.surface).1 :=
  ⟨Equiv.refl _, fun _ => rfl, fun _ => ⟨image_id _, rfl⟩⟩

/-- A composite of diffeomorphisms which preserve the banded points preserves them. -/
theorem isPreserved_trans (f g : PreservingDiffeo P) : P.IsPreserved (f.1.trans g.1).1 := by
  obtain ⟨σ, hσ, hf⟩ := f.2
  obtain ⟨τ, hτ, hg⟩ := g.2
  refine ⟨σ.trans τ, fun i => (hτ (σ i)).trans (hσ i), fun i => ⟨?_, ?_⟩⟩
  · show (g.1.1 ∘ f.1.1) '' (P.interval i '' Icc (-1) 1) = _
    rw [image_comp, (hf i).1, (hg (σ i)).1]
    rfl
  · show g.1.1 (f.1.1 (P.interval i (-1))) = _
    rw [(hf i).2, (hg (σ i)).2]
    rfl

/-- The inverse of a diffeomorphism which preserves the banded points preserves them. -/
theorem isPreserved_symm (f : PreservingDiffeo P) : P.IsPreserved f.1.symm.1 := by
  obtain ⟨σ, hσ, hf⟩ := f.2
  refine ⟨σ.symm, fun i => ?_, fun i => ?_⟩
  · rw [← hσ (σ.symm i), σ.apply_symm_apply]
  · obtain ⟨him, hstart⟩ := hf (σ.symm i)
    rw [σ.apply_symm_apply] at him hstart
    refine ⟨?_, ?_⟩
    · rw [← him, image_image]
      exact (image_congr fun x _ => f.1.1.symm_apply_apply x).trans (image_id' _)
    · rw [← hstart]
      exact f.1.1.symm_apply_apply _

/-- The identity, as a diffeomorphism preserving the banded points. -/
protected def refl (P : BandedPoints S) : PreservingDiffeo P :=
  ⟨OrientedDiffeo.refl S.surface, isPreserved_refl P⟩

/-- The composite `f` followed by `g`. -/
protected def trans (f g : PreservingDiffeo P) : PreservingDiffeo P :=
  ⟨f.1.trans g.1, isPreserved_trans f g⟩

/-- The inverse diffeomorphism. -/
protected def symm (f : PreservingDiffeo P) : PreservingDiffeo P :=
  ⟨f.1.symm, isPreserved_symm f⟩

/-- Two diffeomorphisms which preserve the banded points are isotopic as such when a smooth
isotopy joins them through diffeomorphisms which preserve the banded points: the intervals may
slide along themselves but are neither moved away nor turned round. -/
def Isotopic (f g : PreservingDiffeo P) : Prop :=
  ∃ F : ℝ → PreservingDiffeo P,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun q : ℝ × S.surface.carrier => (F q.1).1.toFun q.2) ∧
      F 0 = f ∧ F 1 = g

/-- An isotopy composed, stage by stage, with a diffeomorphism after it. -/
theorem Isotopic.trans_right {f f' : PreservingDiffeo P} (h : Isotopic f f')
    (g : PreservingDiffeo P) : Isotopic (f.trans g) (f'.trans g) := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  exact ⟨fun t => (F t).trans g, g.1.1.contMDiff.comp hF, rfl, rfl⟩

/-- An isotopy composed, stage by stage, with a diffeomorphism before it. -/
theorem Isotopic.trans_left {g g' : PreservingDiffeo P} (h : Isotopic g g')
    (f : PreservingDiffeo P) : Isotopic (f.trans g) (f.trans g') := by
  obtain ⟨G, hG, rfl, rfl⟩ := h
  exact ⟨fun t => f.trans (G t),
    hG.comp (contMDiff_fst.prodMk (f.1.1.contMDiff.comp contMDiff_snd)), rfl, rfl⟩

/-- The inverses of isotopic diffeomorphisms are isotopic. -/
theorem Isotopic.inv {f g : PreservingDiffeo P} (h : Isotopic f g) :
    Isotopic f.symm g.symm := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  refine ⟨fun t => (F 1).symm.trans ((F (1 - t)).trans (F 0).symm),
    (F 0).1.1.symm.contMDiff.comp (hF.comp ((((contDiff_const (c := (1 : ℝ))).sub
      contDiff_id).contMDiff.comp contMDiff_fst).prodMk
        ((F 1).1.1.symm.contMDiff.comp contMDiff_snd))),
    Subtype.ext (OrientedDiffeo.ext fun y => ?_), Subtype.ext (OrientedDiffeo.ext fun y => ?_)⟩
  · change (F 0).1.1.symm ((F (1 - 0)).1.1 ((F 1).1.1.symm y)) = (F 0).1.1.symm y
    rw [sub_zero, (F 1).1.1.apply_symm_apply]
  · change (F 0).1.1.symm ((F (1 - 1)).1.1 ((F 1).1.1.symm y)) = (F 1).1.1.symm y
    rw [sub_self, (F 0).1.1.symm_apply_apply]

/-- An isotopy through diffeomorphisms preserving the banded points is an isotopy. -/
theorem Isotopic.isotopic {f g : PreservingDiffeo P} (h : Isotopic f g) : f.1.Isotopic g.1 := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  exact ⟨fun t => (F t).1, hF, rfl, rfl⟩

end PreservingDiffeo

/-- The ribbon mapping classes of the surface with banded points: the diffeomorphisms preserving
the coloured banded points, up to isotopy through such diffeomorphisms. -/
def RibbonClass (P : BandedPoints S) : Type :=
  Quot (PreservingDiffeo.Isotopic (P := P))

namespace RibbonClass

/-- The ribbon class of a diffeomorphism which preserves the banded points. -/
def mk (f : PreservingDiffeo P) : RibbonClass P :=
  Quot.mk _ f

/-- The composite of two ribbon classes, the one on the right first. -/
def comp (d c : RibbonClass P) : RibbonClass P :=
  Quot.liftOn₂ d c (fun g f => mk (f.trans g)) (fun g _ _ h => Quot.sound (h.trans_right g))
    (fun _ _ f h => Quot.sound (h.trans_left f))

/-- The inverse of a ribbon class. -/
def inv (c : RibbonClass P) : RibbonClass P :=
  Quot.liftOn c (fun f => mk f.symm) fun _ _ h => Quot.sound h.inv

/-- The class of a ribbon class among all diffeomorphisms, forgetting the banded points. -/
def forget (c : RibbonClass P) : IsotopyClass S.surface S.surface :=
  Quot.liftOn c (fun f => IsotopyClass.mk f.1) fun _ _ h => Quot.sound h.isotopic

end RibbonClass

/-- The underlying set of the extended mapping class group of a surface with coloured banded
points: the pairs of a ribbon mapping class and an integer. -/
def RibbonExtendedClass (P : BandedPoints S) : Type :=
  RibbonClass P × ℤ

namespace RibbonExtendedClass

/-- The element of the extended mapping class group of the surface under an element, forgetting the
banded points. -/
def forget (φ : RibbonExtendedClass P) : S.extendedMappingClassGroup :=
  (φ.1.forget, φ.2)

/-- The product: the classes are composed and the integers are those of the product in the extended
mapping class group of the surface. -/
instance instMul : Mul (RibbonExtendedClass P) :=
  ⟨fun g f => (g.1.comp f.1, (g.forget * f.forget).2)⟩

/-- Forgetting the banded points respects the products. -/
theorem forget_mul (g f : RibbonExtendedClass P) :
    (g * f).forget = g.forget * f.forget := by
  obtain ⟨⟨g⟩, k⟩ := g
  obtain ⟨⟨f⟩, n⟩ := f
  rfl

/-- The **extended mapping class group** `Γ̃` of a surface with coloured banded points: the pairs
`(f, n)` of a ribbon mapping class `f`, a class of diffeomorphisms which preserve the coloured
banded points up to isotopy through such diffeomorphisms, and an integer `n`.  The integers of a
product add up to Wall's triple index of the underlying mapping classes of the surface, so it is a
central extension by the integers of the ribbon mapping class group; the unit is the class of the
identity with the integer zero and the inverse of `(f, n)` is `(f⁻¹, -n)`.

See more: gmw-integral-bases-tqft p.11
See more: gilmer-masbaum-integral-lattices-tqft p.25
Convention: diffeomorphisms stand for homeomorphisms; an interval is kept as a set with its direction; `(f, n)` is the mapping cylinder of `f` of weight `n`, and `g * f` is `f` followed by `g`. -/
instance instGroup : Group (RibbonExtendedClass P) where
  mul_assoc h g f := Prod.ext
    (by
      obtain ⟨⟨h⟩, l⟩ := h
      obtain ⟨⟨g⟩, k⟩ := g
      obtain ⟨⟨f⟩, n⟩ := f
      exact congrArg RibbonClass.mk (Subtype.ext (OrientedDiffeo.ext fun _ => rfl)))
    (by
      show ((h * g).forget * f.forget).2 = (h.forget * (g * f).forget).2
      rw [forget_mul, forget_mul, mul_assoc])
  one := (RibbonClass.mk (PreservingDiffeo.refl P), 0)
  one_mul f := Prod.ext
    (by
      obtain ⟨⟨f⟩, n⟩ := f
      exact congrArg RibbonClass.mk (Subtype.ext (OrientedDiffeo.ext fun _ => rfl)))
    (congrArg (fun x : S.extendedMappingClassGroup => x.2) (one_mul f.forget))
  mul_one f := Prod.ext
    (by
      obtain ⟨⟨f⟩, n⟩ := f
      exact congrArg RibbonClass.mk (Subtype.ext (OrientedDiffeo.ext fun _ => rfl)))
    (congrArg (fun x : S.extendedMappingClassGroup => x.2) (mul_one f.forget))
  inv f := (f.1.inv, -f.2)
  inv_mul_cancel f := by
    obtain ⟨⟨f⟩, n⟩ := f
    exact Prod.ext
      (congrArg RibbonClass.mk (Subtype.ext (OrientedDiffeo.ext fun x => f.1.1.symm_apply_apply x)))
      (congrArg (fun x : S.extendedMappingClassGroup => x.2)
        (inv_mul_cancel (G := S.extendedMappingClassGroup) (IsotopyClass.mk f.1, n)))

end RibbonExtendedClass

/-- The homomorphism `ρ` is the **quantum representation** `ρ_p` of the extended mapping class
group of the surface with the coloured banded points `P`: the pair of the ribbon class of a
diffeomorphism `f` and an integer `n` acts as the operator of the mapping cylinder of `f` of
weight `n` with the strands over the banded points.

See more: gmw-integral-bases-tqft p.11
See more: koberda-santharoubane-quotients-surface-groups-homology p.7
Convention: the operators are those of `WRT.PointStateSpace.IsMappingClassOperator`; every representative of a class is required to give the same operator. -/
def IsRibbonQuantumRepresentation (p : ℕ) (A : ℂˣ) (P : BandedPoints S)
    (ρ : RibbonExtendedClass P →*
      (PointStateSpace p A P ≃ₗ[ℂ] PointStateSpace p A P)) : Prop :=
  ∀ (f : PreservingDiffeo P) (n : ℤ),
    PointStateSpace.IsMappingClassOperator p A P f.1.1 f.1.2 n
      (ρ (RibbonClass.mk f, n)).toLinearMap

end StatementNotions
