/-
Good morphisms of pointed objects at every level of a diagram over Segal's category.
-/
import Canon.HigherCat.LoopGamma
import Canon.Lemmas.HigherCat.GammaDiagramMonoidal
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.Good

/-!
# Good morphisms at every level

In a diagram `P` of categories over Segal's category a pointing of an object at `⟨m⟩` is a
morphism out of the image of an object `E` at `⟨0⟩`, so that the images of pointings are
pointings, strictly. A pointing is framed, and a morphism between pointed objects good, when all
its images at `⟨1⟩` are; it is enough to ask this of the images under the Segal morphisms, as
framed points and good morphisms are closed under products.

* `BraidedDualizability.TensBridge.LabelData.pointAt`, `IsFramedAt`, `IsGoodAt`.
* `isFramedAt_of_projections`, `isGoodAt_of_projections`: the test on Segal morphisms.
* `IsGoodAt.comp`, `IsGoodAt.congr`, `IsGoodAt.push`: closure.
-/

noncomputable section

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.Prod HigherCat HigherCat.SegalDiagram PrTensor

namespace BraidedDualizability.TensBridge.LabelData

variable {P : SegalGamma ⥤ Cat.{v, v}} (hP : SegalDiagram P) (E : gammaLevel P 0) {m n : ℕ}

/-- The image at `⟨m⟩` of the object at `⟨0⟩`. -/
abbrev zeroImage (m : ℕ) : gammaLevel P m :=
  (gammaPr P (SegalGamma.unitHom m)).obj E

omit hP in
/-- Images of the image of the object at `⟨0⟩` are its images. -/
theorem zeroImage_map (g : @Quiver.Hom SegalGamma _ m n) :
    (gammaPr P g).obj (zeroImage E m) = zeroImage E n :=
  (Functor.congr_obj (pr_comp _ g (SegalGamma.hom_zero_ext _ _)) E).symm

/-- The unit as the image of the object at `⟨0⟩` under a map to `⟨1⟩`. -/
def unitAt (g : @Quiver.Hom SegalGamma _ m (1 : ℕ)) :
    hP.unitObj ≅ (gammaPr P g).obj (zeroImage E m) :=
  (gammaPr P gammaFromZero).mapIso (hP.zeroIso _ E) ≪≫
    eqToIso (Functor.congr_obj (pr_comp _ g (SegalGamma.hom_zero_ext _ _)) E)

variable {E} {S T U S' T' : gammaLevel P m}

/-- The point at `⟨1⟩` of a pointing, under a map to `⟨1⟩`. -/
def pointAt (p : zeroImage E m ⟶ S) (g : @Quiver.Hom SegalGamma _ m (1 : ℕ)) :
    hP.unitObj ⟶ (gammaPr P g).obj S :=
  (unitAt hP E g).hom ≫ (gammaPr P g).map p

omit hP in
/-- The image of a pointing. -/
abbrev push (h : @Quiver.Hom SegalGamma _ m n) (p : zeroImage E m ⟶ S) :
    zeroImage E n ⟶ (gammaPr P h).obj S :=
  eqToHom (zeroImage_map E h).symm ≫ (gammaPr P h).map p

variable {k : Type u} [Field k]
  (L : @LabelData k _ (gammaLevel P 1) _ hP.monoidalCategory)

/-- All images at `⟨1⟩` of the pointing are framed. -/
def IsFramedAt (p : zeroImage E m ⟶ S) : Prop :=
  ∀ g : @Quiver.Hom SegalGamma _ m (1 : ℕ),
    letI := hP.monoidalCategory; L.IsFramed (pointAt hP p g)

/-- All images at `⟨1⟩` of the morphism are good between those of the pointings. -/
def IsGoodAt (p : zeroImage E m ⟶ S) (q : zeroImage E m ⟶ T) (f : S ⟶ T) : Prop :=
  ∀ g : @Quiver.Hom SegalGamma _ m (1 : ℕ),
    letI := hP.monoidalCategory; L.IsGood (pointAt hP p g) (pointAt hP q g) ((gammaPr P g).map f)

variable {L} {p : zeroImage E m ⟶ S} {q : zeroImage E m ⟶ T} {r : zeroImage E m ⟶ U}
  {f : S ⟶ T}

theorem IsGoodAt.source (h : IsGoodAt hP L p q f) : IsFramedAt hP L p :=
  fun g => letI := hP.monoidalCategory; (h g).source

theorem IsGoodAt.target (h : IsGoodAt hP L p q f) : IsFramedAt hP L q :=
  fun g => letI := hP.monoidalCategory; (h g).target

/-- The identity of a framed pointing is good. -/
theorem IsFramedAt.isGoodAt_id (h : IsFramedAt hP L p) : IsGoodAt hP L p p (𝟙 S) := fun g => by
  let := hP.monoidalCategory
  rw [CategoryTheory.Functor.map_id]
  exact (h g).isGood_id

/-- Good morphisms are closed under composition. -/
theorem IsGoodAt.comp {f' : T ⟶ U} (h : IsGoodAt hP L p q f) (h' : IsGoodAt hP L q r f') :
    IsGoodAt hP L p r (f ≫ f') := fun g => by
  let := hP.monoidalCategory
  rw [CategoryTheory.Functor.map_comp]
  exact (h g).comp (h' g)

/-- An isomorphism is good between a framed pointing and its image. -/
theorem IsFramedAt.isGoodAt_iso (h : IsFramedAt hP L p) (e : S ≅ T) (he : p ≫ e.hom = q) :
    IsGoodAt hP L p q e.hom := fun g => by
  let := hP.monoidalCategory
  subst he
  have := (h g).isGood_iso ((gammaPr P g).mapIso e)
  simpa [pointAt] using this

/-- The inverse of an isomorphism is good between the image of a framed pointing and it. -/
theorem IsFramedAt.isGoodAt_iso_inv (h : IsFramedAt hP L p) (e : S ≅ T) (he : p ≫ e.hom = q) :
    IsGoodAt hP L q p e.inv := fun g => by
  let := hP.monoidalCategory
  subst he
  have := (h g).isGood_iso_inv ((gammaPr P g).mapIso e)
  simpa [pointAt] using this

/-- Framed pointings move along isomorphisms. -/
theorem IsFramedAt.congr (h : IsFramedAt hP L p) (e : S ≅ T) (he : p ≫ e.hom = q) :
    IsFramedAt hP L q :=
  (h.isGoodAt_iso hP e he).target hP

/-- Good morphisms move along isomorphisms of pointed objects. -/
theorem IsGoodAt.congr {p' : zeroImage E m ⟶ S'} {q' : zeroImage E m ⟶ T'} {f' : S' ⟶ T'}
    (h : IsGoodAt hP L p q f) (eS : S ≅ S') (eT : T ≅ T') (hS : p ≫ eS.hom = p')
    (hT : q ≫ eT.hom = q') (hf : f ≫ eT.hom = eS.hom ≫ f') : IsGoodAt hP L p' q' f' := by
  have hf' : f' = eS.inv ≫ f ≫ eT.hom := by rw [hf, Iso.inv_hom_id_assoc]
  rw [hf']
  exact ((h.source hP).isGoodAt_iso_inv hP eS hS).comp hP
    (h.comp hP ((h.target hP).isGoodAt_iso hP eT hT))

omit hP in
/-- The point of an image of a pointing is the point under the composite. -/
theorem pointAt_push (hP : SegalDiagram P) (h : @Quiver.Hom SegalGamma _ m n)
    (g : @Quiver.Hom SegalGamma _ n (1 : ℕ)) (p : zeroImage E m ⟶ S) :
    pointAt hP (push h p) g =
      pointAt hP p (h ≫ g) ≫ eqToHom (Functor.congr_obj (pr_comp h g rfl) S) := by
  simp [pointAt, unitAt, push, Functor.congr_hom (pr_comp h g rfl) p, eqToHom_map]

/-- Images of framed pointings are framed. -/
theorem IsFramedAt.push (h : IsFramedAt hP L p) (φ : @Quiver.Hom SegalGamma _ m n) :
    IsFramedAt hP L (LabelData.push φ p) := fun g => by
  let := hP.monoidalCategory
  obtain ⟨a⟩ := h (φ ≫ g)
  rw [pointAt_push]
  exact ⟨a.map (eqToIso (Functor.congr_obj (pr_comp φ g rfl) S))⟩

/-- Images of good morphisms are good. -/
theorem IsGoodAt.push (h : IsGoodAt hP L p q f) (φ : @Quiver.Hom SegalGamma _ m n) :
    IsGoodAt hP L (LabelData.push φ p) (LabelData.push φ q) ((gammaPr P φ).map f) := fun g => by
  let := hP.monoidalCategory
  let eS := eqToIso (Functor.congr_obj (pr_comp φ g rfl) S)
  let eT := eqToIso (Functor.congr_obj (pr_comp φ g rfl) T)
  have := ((h (φ ≫ g)).source.isGood_iso_inv eS).comp
    ((h (φ ≫ g)).comp ((h (φ ≫ g)).target.isGood_iso eT))
  rw [pointAt_push, pointAt_push]
  simpa [eS, eT, Functor.congr_hom (pr_comp φ g rfl) f] using this

/-! ### The test on Segal morphisms -/

omit hP in
/-- A property of maps to `⟨1⟩` holds for all of them when it holds for the zero map and the
Segal morphisms and passes to decomposed maps. -/
theorem forall_of_projections {Φ : @Quiver.Hom SegalGamma _ m (1 : ℕ) → Prop}
    (zero : Φ (gammaToZero m ≫ gammaFromZero)) (proj : ∀ β, Φ (SegalGamma.segalMorphism m β))
    (split : ∀ {a b c}, GammaSplit a b c → Φ a → Φ b → Φ c)
    (g : @Quiver.Hom SegalGamma _ m (1 : ℕ)) : Φ g := by
  let cut (t : ℕ) : @Quiver.Hom SegalGamma _ m (1 : ℕ) :=
    SegalGamma.ofFun fun i => if i.val < t then g.hom.toFun i.succ else 0
  suffices h : ∀ t, Φ (cut t) by
    have hg : cut m = g := SegalGamma.hom_ext fun j => by
      refine Fin.cases g.hom.map_point.symm (fun i => ?_) j
      exact if_pos i.isLt
    exact hg ▸ h m
  intro t
  induction t with
  | zero =>
    have hz : cut 0 = gammaToZero m ≫ gammaFromZero := SegalGamma.hom_ext fun j => by
      refine Fin.cases (gammaToZero m ≫ gammaFromZero).hom.map_point.symm (fun i => ?_) j
      rfl
    exact hz ▸ zero
  | succ t ih =>
    have two : ∀ v : Fin 2, v = 0 ∨ v = 1 := by decide
    by_cases ht : ∃ i : Fin m, i.val = t ∧ g.hom.toFun i.succ = 1
    · obtain ⟨i, hi, hv⟩ := ht
      refine split (GammaSplit.ofValues fun j => ?_) ih (proj i)
      refine Fin.cases (Or.inl ⟨rfl, ?_⟩) (fun l => ?_) j
      · exact (SegalGamma.segalMorphism m i).hom.map_point.symm
      change (if l.val < t then g.hom.toFun l.succ else 0) = 0 ∧
          (if l.val < t + 1 then g.hom.toFun l.succ else 0) =
            (if l.val + 1 = i.val + 1 then 1 else 0) ∨
        (if l.val + 1 = i.val + 1 then 1 else (0 : Fin 2)) = 0 ∧
          (if l.val < t + 1 then g.hom.toFun l.succ else 0) =
            (if l.val < t then g.hom.toFun l.succ else 0)
      by_cases hl : l.val = t
      · obtain rfl : l = i := Fin.ext (hl.trans hi.symm)
        exact Or.inl ⟨if_neg (by omega), by rw [if_pos (by omega), if_pos rfl]; exact hv⟩
      · refine Or.inr ⟨if_neg (by omega), ?_⟩
        by_cases hlt : l.val < t
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
    · have he : cut (t + 1) = cut t := SegalGamma.hom_ext fun j => by
        refine Fin.cases rfl (fun l => ?_) j
        change (if l.val < t + 1 then g.hom.toFun l.succ else 0) =
          (if l.val < t then g.hom.toFun l.succ else (0 : Fin 2))
        by_cases hlt : l.val < t
        · rw [if_pos hlt, if_pos (by omega)]
        by_cases hl : l.val = t
        · rw [if_neg hlt, if_pos (by omega)]
          exact (two _).resolve_right fun h => ht ⟨l, hl, h⟩
        · rw [if_neg hlt, if_neg (by omega)]
      exact he ▸ ih

omit hP in
/-- Morphisms of the image of `⟨0⟩` are invertible and parallel ones are equal. -/
theorem map_zero_eq (hP : SegalDiagram P) {S T : gammaLevel P m} (f f' : S ⟶ T) :
    (gammaPr P (gammaToZero m ≫ gammaFromZero)).map f =
        (gammaPr P (gammaToZero m ≫ gammaFromZero)).map f' ∧
      IsIso ((gammaPr P (gammaToZero m ≫ gammaFromZero)).map f) := by
  have h : ∀ (S T : gammaLevel P 0) (f : S ⟶ T), IsIso f := fun S T f => by
    rw [hP.zero_hom_ext f (hP.zeroIso S T).hom]
    infer_instance
  have := h _ _ ((gammaPr P (gammaToZero m)).map f)
  rw [Functor.congr_hom (pr_comp (gammaToZero m) gammaFromZero rfl) f,
    Functor.congr_hom (pr_comp (gammaToZero m) gammaFromZero rfl) f', Functor.comp_map,
    Functor.comp_map, hP.zero_hom_ext ((gammaPr P (gammaToZero m)).map f')
      ((gammaPr P (gammaToZero m)).map f)]
  exact ⟨rfl, inferInstance⟩

omit hP in
/-- A pointing under a decomposed map is the product of its parts, moved by isomorphisms which
commute with all morphisms. -/
theorem exists_split_iso (hP : SegalDiagram P) {a b c : @Quiver.Hom SegalGamma _ m (1 : ℕ)}
    (s : GammaSplit a b c) :
    letI := hP.monoidalCategory
    ∃ e : ∀ S : gammaLevel P m,
        (gammaPr P a).obj S ⊗ (gammaPr P b).obj S ≅ (gammaPr P c).obj S,
      (∀ {S} (p : zeroImage E m ⟶ S),
        tensorPoint (pointAt hP p a) (pointAt hP p b) ≫ (e S).hom = pointAt hP p c) ∧
      ∀ {S T} (f : S ⟶ T),
        ((gammaPr P a).map f ⊗ₘ (gammaPr P b).map f) ≫ (e T).hom =
          (e S).hom ≫ (gammaPr P c).map f := by
  let := hP.monoidalCategory
  let F (S : gammaLevel P m) : (gammaPr P a).obj S ⊗ (gammaPr P b).obj S ≅ (gammaPr P c).obj S :=
    hP.foldIso s (Iso.refl _) (Iso.refl _)
  have hF : ∀ {S T} (f : S ⟶ T), ((gammaPr P a).map f ⊗ₘ (gammaPr P b).map f) ≫ (F T).hom =
      (F S).hom ≫ (gammaPr P c).map f := fun {S T} f => by
    change hP.tensorFunctor.map ((gammaPr P a).map f ×ₘ (gammaPr P b).map f) ≫
      hP.fold s (𝟙 _) (𝟙 _) = hP.fold s (𝟙 _) (𝟙 _) ≫ _
    rw [hP.map_comp_fold, hP.fold_comp_map]
    simp
  let σ : 𝟙_ (gammaLevel P 1) ≅ 𝟙_ _ := unitAt hP E c ≪≫ (F _).symm ≪≫
    tensorIso (unitAt hP E a).symm (unitAt hP E b).symm ≪≫ λ_ (𝟙_ (gammaLevel P 1))
  refine ⟨fun S => scalarAction σ _ ≪≫ F S, fun {S} p => ?_, fun {S T} f => ?_⟩
  · rw [Iso.trans_hom, ← Category.assoc, point_comp_scalarAction]
    simp only [σ, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, tensorPoint, Category.assoc,
      Iso.hom_inv_id_assoc]
    rw [← Category.assoc ((unitAt hP E a).inv ⊗ₘ (unitAt hP E b).inv), tensorHom_comp_tensorHom]
    simp only [pointAt, Iso.inv_hom_id_assoc]
    rw [hF, Iso.inv_hom_id_assoc]
  · rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, scalarAction_natural, Category.assoc,
      Category.assoc, hF]

/-- A pointing is framed when its images under the Segal morphisms are. -/
theorem isFramedAt_of_projections
    (h : ∀ β, letI := hP.monoidalCategory
      L.IsFramed (pointAt hP p (SegalGamma.segalMorphism m β))) : IsFramedAt hP L p := by
  let := hP.monoidalCategory
  refine forall_of_projections ?_ h fun {a b c} s ha hb => ?_
  · have := (map_zero_eq hP p p).2
    obtain ⟨a₀⟩ := L.isFramed_unit
    have e := a₀.map (unitAt hP E (gammaToZero m ≫ gammaFromZero) ≪≫
      asIso ((gammaPr P (gammaToZero m ≫ gammaFromZero)).map p))
    exact ⟨⟨e.cat, e.isCpRigid, e.iso, by simpa [pointAt] using e.point_iso⟩⟩
  · obtain ⟨e, he, -⟩ := exists_split_iso (E := E) hP s
    obtain ⟨x⟩ := ha.tensor hb
    rw [← he p]
    exact ⟨x.map (e S)⟩

/-- A morphism is good when its images under the Segal morphisms are. -/
theorem isGoodAt_of_projections (hp : IsFramedAt hP L p)
    (h : ∀ β, letI := hP.monoidalCategory
      L.IsGood (pointAt hP p (SegalGamma.segalMorphism m β))
        (pointAt hP q (SegalGamma.segalMorphism m β))
        ((gammaPr P (SegalGamma.segalMorphism m β)).map f)) : IsGoodAt hP L p q f := by
  let := hP.monoidalCategory
  refine forall_of_projections ?_ h fun {a b c} s ha hb => ?_
  · obtain ⟨h₁, h₂⟩ := map_zero_eq hP (p ≫ f) q
    have := (map_zero_eq hP f f).2
    have e := (hp (gammaToZero m ≫ gammaFromZero)).isGood_iso
      (asIso ((gammaPr P (gammaToZero m ≫ gammaFromZero)).map f))
    have hh : pointAt hP p (gammaToZero m ≫ gammaFromZero) ≫
        (gammaPr P (gammaToZero m ≫ gammaFromZero)).map f =
          pointAt hP q (gammaToZero m ≫ gammaFromZero) := by
      rw [pointAt, pointAt, Category.assoc, ← Functor.map_comp, h₁]
    rw [asIso_hom, hh] at e
    exact e
  · obtain ⟨e, he, hn⟩ := exists_split_iso (E := E) hP s
    have k := ha.tensor hb
    have := (k.source.isGood_iso_inv (e S)).comp (k.comp (k.target.isGood_iso (e T)))
    rw [he p, he q, hn f, Iso.inv_hom_id_assoc] at this
    exact this

end BraidedDualizability.TensBridge.LabelData

end
