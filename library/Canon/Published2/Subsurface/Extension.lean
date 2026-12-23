/-
Mapping classes of a subsurface extended by the identity.
-/
import Canon.Surface.MappingClassGroup

/-!
# Extension by the identity

A subsurface `S` of a surface `Y` has a mapping class group of its own, which maps to that of `Y`:
a homeomorphism of `S` that fixes the boundary of `S` is extended by the identity of the rest of
`Y`.  When the rest consists of discs, this is the capping homomorphism.

## Main definitions

* `Published2.Subsurface.extendHomeomorph he`: extension of homeomorphisms by the identity, for the
  closed subsurface that is the image of `e : S → Y`.
* `Published2.Subsurface.extendHom he G`: the induced homomorphism of mapping class groups.
-/

open Function Set Topology

noncomputable section

namespace Published2.Subsurface

variable {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y] {e : S → Y}

/-- A continuous family of maps that fix the frontier extends to a continuous family. -/
private theorem continuous_extend (he : IsClosedEmbedding e) {T : Type*} [TopologicalSpace T]
    {f : T → S → S} (hf : Continuous (uncurry f))
    (hfix : ∀ t, ∀ x ∈ e ⁻¹' frontier (range e), f t x = x) :
    Continuous fun p : T × Y => extend e (e ∘ f p.1) id p.2 := by
  have hcl : IsClosedEmbedding (Prod.map id e : T × S → T × Y) := IsClosedEmbedding.id.prodMap he
  have hcover : (univ : Set (T × Y)) =
      range (Prod.map id e : T × S → T × Y) ∪ univ ×ˢ closure (range e)ᶜ := by
    refine (eq_univ_of_forall fun ⟨t, y⟩ => ?_).symm
    by_cases hy : y ∈ range e
    · obtain ⟨x, rfl⟩ := hy
      exact Or.inl ⟨(t, x), rfl⟩
    · exact Or.inr ⟨mem_univ _, subset_closure hy⟩
  rw [← continuousOn_univ, hcover]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hcl.isClosed_range
    (isClosed_univ.prod isClosed_closure)
  · rw [← image_univ (f := Prod.map id e), hcl.isInducing.continuousOn_image_iff, continuousOn_univ]
    exact (he.continuous.comp hf).congr fun p =>
      (he.injective.extend_apply (e ∘ f p.1) id p.2).symm
  · refine continuous_snd.continuousOn.congr fun ⟨t, y⟩ hy => ?_
    by_cases hr : y ∈ range e
    · obtain ⟨x, rfl⟩ := hr
      refine (he.injective.extend_apply _ _ x).trans (congrArg e (hfix t x ?_))
      rw [mem_preimage, frontier_eq_closure_inter_closure]
      exact ⟨subset_closure (mem_range_self x), hy.2⟩
    · exact extend_apply' _ _ _ hr

/-- The extensions of two maps compose to the extension of their composite. -/
private theorem extend_extend (he : IsClosedEmbedding e) (f g : S → S) (y : Y) :
    extend e (e ∘ f) id (extend e (e ∘ g) id y) = extend e (e ∘ f ∘ g) id y := by
  by_cases hy : y ∈ range e
  · obtain ⟨x, rfl⟩ := hy
    simp [he.injective.extend_apply]
  · have hid : ∀ f : S → Y, extend e f id y = y := fun f => extend_apply' _ _ _ hy
    rw [hid, hid, hid]

/-- The extension of the identity is the identity. -/
private theorem extend_eq_self (he : IsClosedEmbedding e) {f : S → S} (hf : ∀ x, f x = x) (y : Y) :
    extend e (e ∘ f) id y = y := by
  by_cases hy : y ∈ range e
  · obtain ⟨x, rfl⟩ := hy
    rw [he.injective.extend_apply, comp_apply, hf]
  · exact extend_apply' _ _ _ hy

/-- A homeomorphism of the closed subsurface `S` of `Y` that fixes the points of `S` on the frontier
of `S` in `Y` is extended to `Y` by the identity outside `S`. -/
def extendHomeomorph (he : IsClosedEmbedding e) :
    Homeomorph.fixing (e ⁻¹' frontier (range e)) →* (Y ≃ₜ Y) where
  toFun f :=
    { toFun := extend e (e ∘ (f : S ≃ₜ S)) id
      invFun := extend e (e ∘ (f : S ≃ₜ S).symm) id
      left_inv := fun y => (extend_extend he _ _ y).trans
        (extend_eq_self he (f : S ≃ₜ S).symm_apply_apply y)
      right_inv := fun y => (extend_extend he _ _ y).trans
        (extend_eq_self he (f : S ≃ₜ S).apply_symm_apply y)
      continuous_toFun := (continuous_extend he (T := Unit) (f := fun _ => (f : S ≃ₜ S))
        ((f : S ≃ₜ S).continuous.comp continuous_snd) fun _ => f.2).comp (.prodMk_right ())
      continuous_invFun := (continuous_extend he (T := Unit) (f := fun _ => (f : S ≃ₜ S).symm)
        ((f : S ≃ₜ S).symm.continuous.comp continuous_snd) fun _ => inv_mem f.2).comp
          (.prodMk_right ()) }
  map_one' := Homeomorph.ext fun y => extend_eq_self he (fun _ => rfl) y
  map_mul' f g := Homeomorph.ext fun y => (extend_extend he (f : S ≃ₜ S) (g : S ≃ₜ S) y).symm

/-- The homeomorphisms of the subsurface `S` that have an extension by the identity in the group `G`
of homeomorphisms of `Y`. -/
def extendable (he : IsClosedEmbedding e) (G : Subgroup (Y ≃ₜ Y)) : Subgroup (S ≃ₜ S) where
  carrier := {f | ∃ hf, extendHomeomorph he ⟨f, hf⟩ ∈ G}
  one_mem' := ⟨one_mem _, (map_one (extendHomeomorph he)).symm ▸ one_mem G⟩
  mul_mem' := fun {f g} ⟨hf, hfG⟩ ⟨hg, hgG⟩ => ⟨mul_mem hf hg,
    (map_mul (extendHomeomorph he) ⟨f, hf⟩ ⟨g, hg⟩).symm ▸ mul_mem hfG hgG⟩
  inv_mem' := fun {f} ⟨hf, hfG⟩ => ⟨inv_mem hf,
    (map_inv (extendHomeomorph he) ⟨f, hf⟩).symm ▸ inv_mem hfG⟩

/-- **Extension by the identity**: the homomorphism of mapping class groups induced by the inclusion
of a closed subsurface `S` of `Y`.  The class of a homeomorphism of `S` goes to the class of its
extension to `Y` by the identity outside `S`.

The mapping class group of `Y` is the group of isotopy classes of a group `G` of homeomorphisms; for
surfaces `G` consists of the homeomorphisms that preserve the orientation and fix the boundary of
`Y`.  That of `S` is then formed by the homeomorphisms of `S` whose extensions belong to `G`.

See more: putman-johnson-homomorphism-its p.7
See more: korkmaz-low-dimensional-homology p.4
Convention: the subsurface is given by a closed embedding `e`, any closed subspace of a space is allowed, and boundary circles of `S` that lie on the boundary of `Y` need not be fixed unless `G` fixes that boundary; isotopies are continuous and run through the groups. -/
def extendHom (he : IsClosedEmbedding e) (G : Subgroup (Y ≃ₜ Y)) :
    extendable he G ⧸ Homeomorph.isotopicToOne (extendable he G) →*
      G ⧸ Homeomorph.isotopicToOne G :=
  QuotientGroup.map _ _
    { toFun := fun f => ⟨extendHomeomorph he ⟨f, f.2.fst⟩, f.2.snd⟩
      map_one' := Subtype.ext (map_one (extendHomeomorph he))
      map_mul' := fun f g => Subtype.ext
        (map_mul (extendHomeomorph he) ⟨f, f.2.fst⟩ ⟨g, g.2.fst⟩) }
    fun f hf => by
      obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 hf
      choose k hk hkF using hF
      refine Homeomorph.isotopicThrough_iff.2 ⟨⟨_, continuous_extend he (f := fun t => k t)
        (F.continuous.congr fun p => (hkF p.1 p.2).symm) fun t => (hk t).fst⟩, fun y => ?_,
        fun y => ?_, fun t => ⟨_, (hk t).snd, fun y => rfl⟩⟩
      · have : (k 0 : S → S) = (f : S ≃ₜ S) := funext fun x => (hkF 0 x).trans (h0 x)
        exact congrArg (fun g : S → S => extend e (e ∘ g) id y) this
      · exact extend_eq_self he (fun x => (hkF 1 x).trans (h1 x)) y

end Published2.Subsurface
