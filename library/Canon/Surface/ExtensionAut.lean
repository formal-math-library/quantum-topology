/-
The action of the mapping class group of a pointed surface on the universal central extension of
its fundamental group.
-/
import Canon.Geometry.Manifold.FlatConnection.SUnModuli
import Canon.Geometry.Manifold.GeometricStructure.Basic
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.HomeomorphAut
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.Surface.PuncturedComplement
import Canon.Lemmas.Surface.PuncturedExtension
import Canon.Lemmas.Topology.CircleClass
import Canon.Surface.ClosedOriented
import Canon.Surface.MappingClassGroup

/-!
# Mapping classes and automorphisms of the extended surface group

Let `S` be a closed oriented surface with a marked point `p`, the puncture of the moduli spaces of
flat connections with central holonomy around `p`, and let `q` be a base point in `S ∖ p`.  The
group `π₁(S ∖ p, q)` maps onto `π₁(S, q)`; dividing it by the commutators with the kernel of this
map gives the universal central extension `π̃₁(S)`, which a marking identifies with
`FlatConnection.SurfaceGroupExtension g`.

A diffeomorphism `f` of `S` fixing `p` acts on `S ∖ p`, and so, after a choice of a path from `f q`
to `q`, on `π̃₁(S)`.  Another path changes this automorphism by an inner one and an isotopy fixing
`p` does not change its outer class, so the mapping class group of `(S, p)` maps homomorphically to
the outer automorphisms of `π̃₁(S)`.

## Main definitions

* `Surface.PuncturedExtension p q`: the extension read in `π₁(S ∖ p, q)`.
* `Surface.Mod.extensionOuterAction Sg μ`: the homomorphism to its outer automorphisms, in the
  marking `μ`.
* `Surface.Mod.InducesExtensionAut Sg μ φ α`: the automorphism `α` represents the image of `φ`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Surface

variable {S : Type*} [TopologicalSpace S]

section Diffeo

variable {p : S} [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {o : Manifold.Orientation (𝓡 2) S}

/-- The homeomorphism of `S ∖ p` given by a diffeomorphism of `S` fixing `p`. -/
def puncturedHomeo (f : diffeoGroup o ({p} : Set S)) : ({p}ᶜ : Set S) ≃ₜ ({p}ᶜ : Set S) :=
  (f : S ≃ₜ S).subtype fun x => by
    have h : (f : S ≃ₜ S) '' ({p} : Set S) = {p} := f.2.2
    rw [Set.image_singleton, Set.singleton_eq_singleton_iff] at h
    change x ≠ p ↔ (f : S ≃ₜ S) x ≠ p
    rw [not_iff_not]
    exact ⟨fun e => e ▸ h, fun e => (f : S ≃ₜ S).injective (e.trans h.symm)⟩

end Diffeo

variable {p : S} {q : ({p}ᶜ : Set S)}

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

variable {g : ℕ} (Sg : ClosedOriented S g)
  (μ : PuncturedExtension p q ≃* FlatConnection.SurfaceGroupExtension g)

/-- The outer automorphism of the standard extension given, in the marking `μ`, by a
diffeomorphism fixing `p`. -/
def diffeoExtensionClass (f : diffeoGroup Sg.orientation ({p} : Set S)) :
    OuterMulAut (FlatConnection.SurfaceGroupExtension g) :=
  haveI : PathConnectedSpace ({p}ᶜ : Set S) :=
    (Sg.isOfType.compl_of_closed (Set.finite_singleton p)).pathConnectedSpace
  QuotientGroup.mk <| MulAut.congr μ <| puncturedExtensionAut (puncturedHomeo f) f (fun _ => rfl)
    (PathConnectedSpace.somePath (puncturedHomeo f q) q)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
/-- Inner automorphisms of `π̃₁(S)` have trivial class in the marking. -/
theorem mk_congr_conj (a : PuncturedExtension p q) :
    (QuotientGroup.mk (MulAut.congr μ (MulAut.conj a)) :
      OuterMulAut (FlatConnection.SurfaceGroupExtension g)) = 1 :=
  (QuotientGroup.eq_one_iff _).2 ⟨μ a, MulEquiv.ext fun z => by
    simp [MulAut.congr, map_mul, map_inv]⟩

/-- Any path gives the same outer automorphism. -/
theorem diffeoExtensionClass_eq (f : diffeoGroup Sg.orientation ({p} : Set S))
    (γ : Path (puncturedHomeo f q) q) :
    diffeoExtensionClass Sg μ f = QuotientGroup.mk
      (MulAut.congr μ (puncturedExtensionAut (puncturedHomeo f) f (fun _ => rfl) γ)) := by
  have := (Sg.isOfType.compl_of_closed (Set.finite_singleton p)).pathConnectedSpace
  unfold diffeoExtensionClass
  generalize PathConnectedSpace.somePath (puncturedHomeo f q) q = γ'
  have h : puncturedExtensionAut (puncturedHomeo f) f (fun _ => rfl) γ =
      MulAut.conj (QuotientGroup.mk (FundamentalGroup.Concat.mk (γ.symm.trans γ'))) *
        puncturedExtensionAut (puncturedHomeo f) f (fun _ => rfl) γ' := by
    refine MulEquiv.ext fun z => QuotientGroup.induction_on z fun y => ?_
    exact congrArg QuotientGroup.mk
      (DFunLike.congr_fun ((puncturedHomeo f).mulAutFundamentalGroup_change_path γ γ') y)
  rw [h, map_mul, QuotientGroup.mk_mul, mk_congr_conj, one_mul]

/-- The outer automorphism of a composite is the product. -/
theorem diffeoExtensionClass_mul (f k : diffeoGroup Sg.orientation ({p} : Set S)) :
    diffeoExtensionClass Sg μ (f * k) =
      diffeoExtensionClass Sg μ f * diffeoExtensionClass Sg μ k := by
  have := (Sg.isOfType.compl_of_closed (Set.finite_singleton p)).pathConnectedSpace
  let γ := PathConnectedSpace.somePath (puncturedHomeo f q) q
  let δ := PathConnectedSpace.somePath (puncturedHomeo k q) q
  have hfk : puncturedHomeo (f * k) = puncturedHomeo f * puncturedHomeo k := rfl
  rw [diffeoExtensionClass_eq Sg μ f γ, diffeoExtensionClass_eq Sg μ k δ, ← QuotientGroup.mk_mul,
    ← map_mul, diffeoExtensionClass_eq Sg μ (f * k) ((δ.map (puncturedHomeo f).continuous).trans γ)]
  refine congrArg (fun z => QuotientGroup.mk (MulAut.congr μ z)) ?_
  refine MulEquiv.ext fun z => QuotientGroup.induction_on z fun y => ?_
  exact congrArg QuotientGroup.mk (DFunLike.congr_fun
    (Homeomorph.mulAutFundamentalGroup_comp (puncturedHomeo f) (puncturedHomeo k) γ δ) y)

/-- A diffeomorphism isotopic to the identity through diffeomorphisms fixing `p` has the trivial
outer automorphism. -/
theorem diffeoExtensionClass_eq_one (f : diffeoGroup Sg.orientation ({p} : Set S))
    (hf : f ∈ smoothIsotopicToOne Sg.orientation ({p} : Set S)) :
    diffeoExtensionClass Sg μ f = 1 := by
  have hone : diffeoExtensionClass Sg μ 1 = 1 := by
    have h := diffeoExtensionClass_mul Sg μ 1 1
    rwa [mul_one, left_eq_mul] at h
  obtain ⟨F, hF, hs, hF₀, hF₁⟩ := hf
  let H : ContinuousMap.Homotopy
      ((puncturedHomeo f : ({p}ᶜ : Set S) ≃ₜ ({p}ᶜ : Set S)) : C(({p}ᶜ : Set S), ({p}ᶜ : Set S)))
      ((puncturedHomeo (1 : diffeoGroup Sg.orientation ({p} : Set S)) :
        ({p}ᶜ : Set S) ≃ₜ ({p}ᶜ : Set S)) : C(({p}ᶜ : Set S), ({p}ᶜ : Set S))) :=
    { toFun := fun z => ⟨F z.1 z.2, ((puncturedHomeo ⟨F z.1, hF z.1⟩) z.2).2⟩
      continuous_toFun := (hs.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun x => Subtype.ext (congrArg (fun e : S ≃ₜ S => e x) hF₀)
      map_one_left := fun x => Subtype.ext (congrArg (fun e : S ≃ₜ S => e x) hF₁) }
  have := (Sg.isOfType.compl_of_closed (Set.finite_singleton p)).pathConnectedSpace
  let δ := PathConnectedSpace.somePath
    (puncturedHomeo (1 : diffeoGroup Sg.orientation ({p} : Set S)) q) q
  rw [diffeoExtensionClass_eq Sg μ f ((H.evalAt q).trans δ), ← hone,
    diffeoExtensionClass_eq Sg μ 1 δ]
  refine congrArg (fun z => QuotientGroup.mk (MulAut.congr μ z)) ?_
  refine MulEquiv.ext fun z => QuotientGroup.induction_on z fun y => ?_
  exact congrArg QuotientGroup.mk
    (DFunLike.congr_fun (Homeomorph.mulAutFundamentalGroup_of_homotopy H δ) y)

/-- The homomorphism from the mapping class group of `S` with the marked point `p` to the outer
automorphisms of the universal central extension of `π₁(S)`, in the marking `μ`. -/
def Mod.extensionOuterAction :
    Mod Sg.orientation ({p} : Set S) →*
      OuterMulAut (FlatConnection.SurfaceGroupExtension g) :=
  QuotientGroup.lift (smoothIsotopicToOne Sg.orientation ({p} : Set S))
    (MonoidHom.mk' (diffeoExtensionClass Sg μ) (diffeoExtensionClass_mul Sg μ))
    fun f hf => diffeoExtensionClass_eq_one Sg μ f hf

/-- The mapping class `φ` of the closed oriented surface `S` with the puncture `p` *induces* the
automorphism `α` of the universal central extension of the surface group, in the marking `μ`, if
the outer class of `α` is the image of `φ` under `Surface.Mod.extensionOuterAction`, the
homomorphism of pointed mapping classes given by the action on the loops of `S ∖ p`.

See more: andersen-asymptotic-faithfulness p.5
Original citation: Farb, Margalit, A Primer on Mapping Class Groups.
See more: standard notion (the action of the mapping class group of a pointed surface on the fundamental group
of its complement, up to inner automorphisms; Chen, Circle action of the punctured mapping class
group and cross homomorphism, arXiv:2301.06247, before Claim 2.1)
Convention: `Γ` is taken fixing the puncture `p`, as `π̃₁` is read in `S ∖ p`: on classes of `S` alone the action is given only up to the non-inner twists `x ↦ x·J^c(x)`, not as a homomorphism. `μ` is the marking that identifies `π̃₁` with the presented group; changing it conjugates the action. -/
def Mod.InducesExtensionAut (φ : Mod Sg.orientation ({p} : Set S))
    (α : FlatConnection.SurfaceGroupExtension.centreAut g) : Prop :=
  Mod.extensionOuterAction Sg μ φ =
    QuotientGroup.mk (α : MulAut (FlatConnection.SurfaceGroupExtension g))

end Surface
