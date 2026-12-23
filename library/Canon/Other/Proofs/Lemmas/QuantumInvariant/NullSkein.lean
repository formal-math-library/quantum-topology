import Canon.Other.Proofs.Lemmas.TQFT.Collar.Kernel
import Canon.Other.Proofs.QuantumInvariant.QuantumRep.Basic

/-!
# Null skeins in space

A null skein has image zero under every embedding of the thickened surface in space that comes, up
to a smooth family of embeddings, from a collar of standard handlebodies and an embedding of the
surface in their boundary. A skein that pairs to zero with all outside links along every
embedding of the thickened surface in space is null.

## Main results

* `Canon.QuantumRep.mem_nullSkeinIdeal_of_forall_pairing`: the sufficient condition;
* `Canon.QuantumRep.IsCollarEmbedding`: the embeddings in space that come from collars;
* `Canon.QuantumRep.map_eq_zero_of_mem_nullSkeinIdeal`: null skeins vanish along them.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

section Union

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {o : ManifoldOrientation I M} {o' : ManifoldOrientation J N} {R : Type*} [CommRing R] {A : Rˣ}

/-- The union with a link without components is the image. -/
lemma SkeinModule.unionMap_eq_map_of_numComponents_eq_zero {f : M → N} (hf : ContMDiff I J ∞ f)
    (hinj : Function.Injective f) (ho : IsOrientationPreserving o o' f) (K : FramedLink J N)
    (hK : Disjoint K.image (range f)) (hn : K.numComponents = 0) :
    SkeinModule.unionMap R A hf hinj ho K hK = SkeinModule.map R A hf hinj ho := by
  refine SkeinModule.hom_ext fun L => ?_
  rw [SkeinModule.map_mk, SkeinModule.unionMap_mk]
  obtain ⟨n, band, hK'⟩ := K
  obtain rfl : n = 0 := hn
  refine Eq.symm ?_
  refine SkeinModule.mk_eq_mk_of_isIsotopic (.rel _ _ (.of_band_eq
    (finCongr (Nat.add_zero _).symm) (fun _ => false) fun i t => ?_))
  show Fin.append (L.map hf hinj ho.injective_mfderiv).band band _ t =
    (L.map hf hinj ho.injective_mfderiv).band i t
  refine (congrFun (congrArg _ (Fin.ext ?_)) t).trans (congrFun (Fin.append_left _ _ i) t)
  rfl

end Union

namespace QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold J ∞ F']
  {o : ManifoldOrientation I F} {o' : ManifoldOrientation J F'}
  {R : Type*} [CommRing R] {A : Rˣ}

variable [Fact (Module.finrank ℝ E = 2)] [T2Space F] in
/-- A skein that pairs to zero with all outside links along every orientation preserving embedding
of the thickened surface in space is null. -/
theorem mem_nullSkeinIdeal_of_forall_pairing {x : SkeinAlgebra o R A}
    (hx : ∀ (f : F × openUnitInterval → EuclideanSpace ℝ (Fin 3))
      (hf : ContMDiff (I.prod 𝓘(ℝ)) (𝓡 3) ∞ f) (hinj : Function.Injective f)
      (ho : IsOrientationPreserving (Skein.thickeningOrientation o) (standardOrientation 3) f),
      x ∈ pairingRadical R A hf hinj ho) :
    x ∈ nullSkeinIdeal o R A :=
  (mem_nullSkeinIdeal o R A).2 fun _ _ _ hc _ he hei heo =>
    hc.operator_eq_zero_of_forall_pairing (Φ := (bhmvRepresentation R A hc).toLinearMap) he hei heo
      (isTQFTOperator_bhmvRepresentation R A hc) hx

/-- An embedding `f` of the thickened surface in space comes from a collar if a smooth family of
embeddings joins it to the composite of a collar of standard handlebodies with an embedding of the
surface in the closed surface bounding them. -/
def IsCollarEmbedding (o : ManifoldOrientation I F)
    (f : F × openUnitInterval → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ (G : ClosedOrientedManifold 2) (genera : List ℕ)
    (c : G.carrier × openUnitInterval → standardHandlebodyUnion genera)
    (_ : IsBoundaryCollar (Skein.thickeningOrientation G.orientation)
      (standardHandlebodyOrientation genera) c)
    (e : F → G.carrier) (_ : ContMDiff I (𝓡 2) ∞ e) (_ : Function.Injective e)
    (_ : IsOrientationPreserving o G.orientation e)
    (g : ℝ → F × openUnitInterval → EuclideanSpace ℝ (Fin 3)),
    ContMDiff (𝓘(ℝ).prod (I.prod 𝓘(ℝ))) (𝓡 3) ∞ (fun p : ℝ × _ => g p.1 p.2) ∧
      (∀ s, Function.Injective (g s)) ∧
      (∀ s p, Function.Injective (mfderiv (I.prod 𝓘(ℝ)) (𝓡 3) (g s) p)) ∧
      g 0 = Subtype.val ∘ c ∘ Prod.map e id ∧ g 1 = f

/-- A collar composed with an embedding of the surface comes from a collar. -/
lemma isCollarEmbedding_collar {G : ClosedOrientedManifold 2} {genera : List ℕ}
    {c : G.carrier × openUnitInterval → standardHandlebodyUnion genera}
    (hc : IsBoundaryCollar (Skein.thickeningOrientation G.orientation)
      (standardHandlebodyOrientation genera) c) {e : F → G.carrier}
    (he : ContMDiff I (𝓡 2) ∞ e) (hei : Function.Injective e)
    (heo : IsOrientationPreserving o G.orientation e) :
    IsCollarEmbedding o (Subtype.val ∘ c ∘ Prod.map e id) :=
  ⟨G, genera, c, hc, e, he, hei, heo, fun _ => Subtype.val ∘ c ∘ Prod.map e id,
    (contMDiff_subtype_val.comp (hc.contMDiff.comp (Skein.contMDiff_thicken he))).comp
      contMDiff_snd,
    fun _ => Subtype.val_injective.comp (hc.injective.comp (hei.prodMap Function.injective_id)),
    fun _ => injective_mfderiv_comp contMDiff_subtype_val
      (hc.contMDiff.comp (Skein.contMDiff_thicken he))
      (isOrientationPreserving_standardHandlebodyOrientation genera).injective_mfderiv
      (injective_mfderiv_comp hc.contMDiff (Skein.contMDiff_thicken he) hc.injective_mfderiv
        (Skein.isOrientationPreserving_thicken he heo).injective_mfderiv), rfl, rfl⟩

/-- The collar of a closed surface comes from a collar. -/
lemma isCollarEmbedding_val {G : ClosedOrientedManifold 2} {genera : List ℕ}
    {c : G.carrier × openUnitInterval → standardHandlebodyUnion genera}
    (hc : IsBoundaryCollar (Skein.thickeningOrientation G.orientation)
      (standardHandlebodyOrientation genera) c) :
    IsCollarEmbedding G.orientation (Subtype.val ∘ c) :=
  isCollarEmbedding_collar hc contMDiff_id Function.injective_id
    (isOrientationPreserving_id G.orientation)

/-- An embedding that comes from a collar still does after restriction along an embedding of
surfaces. -/
lemma IsCollarEmbedding.comp {f : F' × openUnitInterval → EuclideanSpace ℝ (Fin 3)}
    (hf : IsCollarEmbedding o' f) {j : F → F'} (hj : ContMDiff I J ∞ j)
    (hji : Function.Injective j) (hjo : IsOrientationPreserving o o' j) :
    IsCollarEmbedding o (f ∘ Prod.map j id) := by
  obtain ⟨G, genera, c, hc, e, he, hei, heo, g, hg, hgi, hgimm, h0, h1⟩ := hf
  refine ⟨G, genera, c, hc, e ∘ j, he.comp hj, hei.comp hji,
    heo.comp hjo (he.mdifferentiable (by simp)) (hj.mdifferentiable (by simp)),
    fun s => g s ∘ Prod.map j id,
    hg.comp (contMDiff_fst.prodMk ((Skein.contMDiff_thicken hj).comp contMDiff_snd)),
    fun s => (hgi s).comp (hji.prodMap Function.injective_id),
    fun s => injective_mfderiv_comp (hg.comp (contMDiff_const.prodMk contMDiff_id))
      (Skein.contMDiff_thicken hj) (hgimm s)
      (Skein.isOrientationPreserving_thicken hj hjo).injective_mfderiv,
    funext fun p => congrFun h0 _, funext fun p => congrFun h1 _⟩

/-- A skein that acts by zero through a collar and an embedding in its surface has image zero in
space under any embedding joined to their composite by a family of embeddings. -/
theorem map_eq_zero_of_operator_eq_zero {G : ClosedOrientedManifold 2} {genera : List ℕ}
    {c : G.carrier × openUnitInterval → standardHandlebodyUnion genera}
    (hc : IsBoundaryCollar (Skein.thickeningOrientation G.orientation)
      (standardHandlebodyOrientation genera) c) {e : F → G.carrier}
    (he : ContMDiff I (𝓡 2) ∞ e) (hei : Function.Injective e)
    (heo : IsOrientationPreserving o G.orientation e) {x : SkeinAlgebra o R A}
    (hx : bhmvRepresentation R A hc (SkeinAlgebra.inducedMap R A he hei heo x) = 0)
    {g : ℝ → F × openUnitInterval → EuclideanSpace ℝ (Fin 3)}
    (hg : ContMDiff (𝓘(ℝ).prod (I.prod 𝓘(ℝ))) (𝓡 3) ∞ fun p : ℝ × _ => g p.1 p.2)
    (hgi : ∀ s, Function.Injective (g s))
    (hgimm : ∀ s p, Function.Injective (mfderiv (I.prod 𝓘(ℝ)) (𝓡 3) (g s) p))
    (h0 : g 0 = Subtype.val ∘ c ∘ Prod.map e id)
    {f : F × openUnitInterval → EuclideanSpace ℝ (Fin 3)} (h1 : g 1 = f)
    (hf : ContMDiff (I.prod 𝓘(ℝ)) (𝓡 3) ∞ f) (hinj : Function.Injective f)
    (ho : IsOrientationPreserving (Skein.thickeningOrientation o) (standardOrientation 3) f) :
    SkeinModule.map R A hf hinj ho x = 0 := by
  have h := (hc.operator_eq_zero_iff (Φ := (bhmvRepresentation R A hc).toLinearMap) he hei heo
    (isTQFTOperator_bhmvRepresentation R A hc) x).1 hx (FramedLink.emptyLink _ _)
    (by simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink])
        (FramedLink.emptyLink _ _)
    (by simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink])
  rw [SkeinModule.unionMap_eq_map_of_numComponents_eq_zero _ _ _ _ _ rfl] at h
  refine Eq.trans ?_ h
  have hf₀ : ContMDiff (I.prod 𝓘(ℝ)) (𝓡 3) ∞ (Subtype.val ∘ c ∘ Prod.map e id) :=
    contMDiff_subtype_val.comp (hc.contMDiff.comp (Skein.contMDiff_thicken he))
  have ho₀ : IsOrientationPreserving (Skein.thickeningOrientation o) (standardOrientation 3)
      (Subtype.val ∘ c ∘ Prod.map e id) :=
    (isOrientationPreserving_standardHandlebodyOrientation genera).comp
      (hc.isOrientationPreserving.comp (Skein.isOrientationPreserving_thicken he heo)
        (hc.contMDiff.mdifferentiable (by simp))
        ((Skein.contMDiff_thicken he).mdifferentiable (by simp)))
      (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp))
      ((hc.contMDiff.comp (Skein.contMDiff_thicken he)).mdifferentiable (by simp))
  rw [← SkeinModule.map_eq_of_family (R := R) (A := A) hg hgi hgimm h0 h1 hf₀ hf
    (Subtype.val_injective.comp (hc.injective.comp (hei.prodMap Function.injective_id))) hinj
    ho₀ ho]
  refine LinearMap.congr_fun (SkeinModule.hom_ext fun L => ?_) x
  rw [SkeinModule.map_mk, SkeinModule.map_mk]
  refine SkeinModule.mk_eq_mk_of_isIsotopic ?_
  have h := ((FramedLink.isIsotopic_map_vmap Skein.upperHalf L).map hf₀
    (Subtype.val_injective.comp (hc.injective.comp (hei.prodMap Function.injective_id)))
    ho₀.injective_mfderiv)
  rw [FramedLink.map_map (hgf := hf₀.comp (Skein.Subinterval.contMDiff_vmap I _))
    (hgfinj := (Subtype.val_injective.comp (hc.injective.comp
      (hei.prodMap Function.injective_id))).comp (Skein.Subinterval.vmap_injective _))
    (hgfimm := injective_mfderiv_comp hf₀ (Skein.Subinterval.contMDiff_vmap I _)
      ho₀.injective_mfderiv (Skein.Subinterval.injective_mfderiv_vmap I _))] at h
  have he₁ : Subtype.val ∘ IsBoundaryCollar.upperEmbedding c e =
      (Subtype.val ∘ c ∘ Prod.map e id) ∘ Skein.upperHalf.vmap F := by
    rw [← Skein.raise_eq_vmap]; rfl
  rw [L.map_congr he₁ (hf' := hf₀.comp (Skein.Subinterval.contMDiff_vmap I _))
    (hinj' := (Subtype.val_injective.comp (hc.injective.comp
      (hei.prodMap Function.injective_id))).comp (Skein.Subinterval.vmap_injective _))
    (himm' := injective_mfderiv_comp hf₀ (Skein.Subinterval.contMDiff_vmap I _)
      ho₀.injective_mfderiv (Skein.Subinterval.injective_mfderiv_vmap I _))]
  exact Relation.EqvGen.symm _ _ h

variable [Fact (Module.finrank ℝ E = 2)] [T2Space F] in
/-- A null skein has image zero under every embedding in space that comes from a collar. -/
theorem map_eq_zero_of_mem_nullSkeinIdeal {x : SkeinAlgebra o R A}
    (hx : x ∈ nullSkeinIdeal o R A) {f : F × openUnitInterval → EuclideanSpace ℝ (Fin 3)}
    (hfc : IsCollarEmbedding o f) (hf : ContMDiff (I.prod 𝓘(ℝ)) (𝓡 3) ∞ f)
    (hinj : Function.Injective f)
    (ho : IsOrientationPreserving (Skein.thickeningOrientation o) (standardOrientation 3) f) :
    SkeinModule.map R A hf hinj ho x = 0 := by
  obtain ⟨G, genera, c, hc, e, he, hei, heo, g, hg, hgi, hgimm, h0, h1⟩ := hfc
  exact map_eq_zero_of_operator_eq_zero hc he hei heo ((mem_nullSkeinIdeal o R A).1 hx _ _ _ hc _
    he hei heo) hg hgi hgimm h0 h1 hf hinj ho

/-- The image in space of a skein pushed along an embedding of surfaces. -/
theorem map_algebraMap_apply {f : F → F'} (hf : ContMDiff I J ∞ f) (hfi : Function.Injective f)
    (hfo : IsOrientationPreserving o o' f) {g : F' × openUnitInterval → EuclideanSpace ℝ (Fin 3)}
    (hg : ContMDiff (J.prod 𝓘(ℝ)) (𝓡 3) ∞ g) (hgi : Function.Injective g)
    (hgo : IsOrientationPreserving (Skein.thickeningOrientation o') (standardOrientation 3) g)
    {h : F × openUnitInterval → EuclideanSpace ℝ (Fin 3)}
    (hh : ContMDiff (I.prod 𝓘(ℝ)) (𝓡 3) ∞ h) (hhi : Function.Injective h)
    (hho : IsOrientationPreserving (Skein.thickeningOrientation o) (standardOrientation 3) h)
    (hcomp : ∀ p, g (f p.1, p.2) = h p) (x : SkeinAlgebra o R A) :
    SkeinModule.map R A hg hgi hgo (SkeinAlgebra.inducedMap R A hf hfi hfo x) =
      SkeinModule.map R A hh hhi hho x := by
  obtain rfl : g ∘ Prod.map f id = h := funext hcomp
  refine LinearMap.congr_fun (f := (SkeinModule.map R A hg hgi hgo).comp
    (SkeinAlgebra.mapLinear R A hf hfi hfo)) (SkeinModule.hom_ext fun L => ?_) x
  show SkeinModule.map R A hg hgi hgo (SkeinAlgebra.mapLinear R A hf hfi hfo
    (SkeinAlgebra.mk o R A L)) = _
  rw [SkeinAlgebra.mapLinear_mk, SkeinAlgebra.mk, SkeinModule.map_mk, SkeinModule.map_mk]
  refine SkeinModule.mk_eq_mk_of_isIsotopic
    (.rel _ _ (.of_band_eq (Equiv.refl _) (fun _ => false) fun i t => ?_))
  exact tangentMap_comp_at _ (hg.mdifferentiable (by simp) _)
    ((Skein.contMDiff_thicken hf).mdifferentiable (by simp) _)

/-- A commuting square of embeddings of surfaces gives equal images in space. -/
theorem map_algebraMap_comm {φ : F → F} (hφ : ContMDiff I I ∞ φ) (hφi : Function.Injective φ)
    (hφo : IsOrientationPreserving o o φ) {ψ : F' → F'} (hψ : ContMDiff J J ∞ ψ)
    (hψi : Function.Injective ψ) (hψo : IsOrientationPreserving o' o' ψ)
    {j : F → F'} (hj : ContMDiff I J ∞ j) (hji : Function.Injective j)
    (hjo : IsOrientationPreserving o o' j) (hsq : ∀ z, ψ (j z) = j (φ z))
    {g : F' × openUnitInterval → EuclideanSpace ℝ (Fin 3)}
    (hg : ContMDiff (J.prod 𝓘(ℝ)) (𝓡 3) ∞ g) (hgi : Function.Injective g)
    (hgo : IsOrientationPreserving (Skein.thickeningOrientation o') (standardOrientation 3) g)
    {e : F × openUnitInterval → EuclideanSpace ℝ (Fin 3)}
    (he : ContMDiff (I.prod 𝓘(ℝ)) (𝓡 3) ∞ e) (hei : Function.Injective e)
    (heo : IsOrientationPreserving (Skein.thickeningOrientation o) (standardOrientation 3) e)
    (hge : ∀ p, g (j p.1, p.2) = e p) (x : SkeinAlgebra o R A) :
    SkeinModule.map R A hg hgi hgo
        (SkeinAlgebra.inducedMap R A hψ hψi hψo (SkeinAlgebra.inducedMap R A hj hji hjo x)) =
      SkeinModule.map R A he hei heo (SkeinAlgebra.inducedMap R A hφ hφi hφo x) := by
  have hψ' := Skein.contMDiff_thicken hψ
  have hψio : IsOrientationPreserving (Skein.thickeningOrientation o') (standardOrientation 3)
      (g ∘ Prod.map ψ id) :=
    hgo.comp (Skein.isOrientationPreserving_thicken hψ hψo) (hg.mdifferentiable (by simp))
      (hψ'.mdifferentiable (by simp))
  have hφ' := Skein.contMDiff_thicken hφ
  have hφio : IsOrientationPreserving (Skein.thickeningOrientation o) (standardOrientation 3)
      (e ∘ Prod.map φ id) :=
    heo.comp (Skein.isOrientationPreserving_thicken hφ hφo) (he.mdifferentiable (by simp))
      (hφ'.mdifferentiable (by simp))
  rw [map_algebraMap_apply hψ hψi hψo hg hgi hgo (hg.comp hψ')
      (hgi.comp (hψi.prodMap Function.injective_id)) hψio (fun _ => rfl),
    map_algebraMap_apply hφ hφi hφo he hei heo (he.comp hφ')
      (hei.comp (hφi.prodMap Function.injective_id)) hφio (fun _ => rfl)]
  exact map_algebraMap_apply hj hji hjo _ _ _ _ _ _
    (fun p => show g (ψ (j p.1), p.2) = e (φ p.1, p.2) by rw [hsq, hge (φ p.1, p.2)]) x

end QuantumRep

end Canon

end
