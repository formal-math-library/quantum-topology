import Canon.ClassicalLanglands.AffineGrassmannian
import Canon.ClassicalLanglands.GraphsComplement
import Canon.Lemmas.ComplementaryLemmas.Opers.FormalCoordinates

/-!
# Bundles with a formal coordinate and a trivialisation at a point

Let `X` be a separated scheme over `k` with an affine open `Spec B`, and let `G = Spec H` be an
affine group scheme over `k`.  For a `k`-algebra `R` the set `M^(R)` consists of the isomorphism
classes of triples of a formal coordinate `α : Spec R⟦t⟧ → Spec B`, a `G`-torsor on the complement
of its graph in `X × Spec R` and a trivialisation of that torsor on the punctured disc
`Spec R((t))`.  The loop group `G(R((t)))` changes the trivialisation and `Aut O(R)` the coordinate.

## Main definitions

* `ComplementaryLemmas.puncturedCoordinate`: the punctured disc in the complement of the graph.
* `ComplementaryLemmas.levelBundles`: the set `M^(R)` with the action of `Aut O(R) ⋉ G(R((t)))`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands ComplementaryLemmas.FormalCoordinate
open scoped LaurentSeries PowerSeries MonObj

universe u

namespace ComplementaryLemmas

section Trivialisation

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {U Y U' Y' : Over B} {j : U ⟶ Y} {j' : U' ⟶ Y'}

/-- The trivialised torsor with the trivialisation `a.triv` changed by a point `g` of `G`. -/
abbrev changeTriv (g : U ⟶ G) (a : TrivialisedTorsor G j) : TrivialisedTorsor G j where
  torsor := a.torsor
  triv := lift a.triv g⁻¹ ≫ a.torsor.act
  triv_proj := by rw [Category.assoc, a.torsor.act_proj, lift_fst_assoc, a.triv_proj]

/-- The points of `G` over `U` act on the torsors trivialised over `U`, up to isomorphism: `g`
sends the trivialisation `γ` to `γ g⁻¹`. -/
instance : MulAction (U ⟶ G) (TrivialisedTorsor.Class G j) where
  smul g := Quotient.map (changeTriv g) fun a b ⟨e, he⟩ => ⟨e, by
    change (lift a.triv g⁻¹ ≫ a.torsor.act) ≫ e.hom.hom = lift b.triv g⁻¹ ≫ b.torsor.act
    rw [Category.assoc, e.hom.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd, he]⟩
  one_smul c := by
    obtain ⟨a, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c
    refine TrivialisedTorsor.toClass_eq_iff.2 ⟨Iso.refl _, (Category.comp_id _).trans ?_⟩
    change lift a.triv 1⁻¹ ≫ a.torsor.act = a.triv
    rw [inv_one, a.torsor.action.act_one_point]
  mul_smul g h c := by
    obtain ⟨a, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c
    refine TrivialisedTorsor.toClass_eq_iff.2 ⟨Iso.refl _, (Category.comp_id _).trans ?_⟩
    change lift a.triv (g * h)⁻¹ ≫ a.torsor.act =
      lift (lift a.triv h⁻¹ ≫ a.torsor.act) g⁻¹ ≫ a.torsor.act
    rw [mul_inv_rev, a.torsor.action.act_mul]

/-- Inverse image is compatible with the change of the trivialisation. -/
theorem pullback_smul (g : U ⟶ G) (c : TrivialisedTorsor.Class G j) (f : Y' ⟶ Y) (f' : U' ⟶ U)
    (w : f' ≫ j = j' ≫ f) : (g • c).pullback f f' w = (f' ≫ g) • c.pullback f f' w := by
  obtain ⟨a, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c
  refine TrivialisedTorsor.toClass_eq_iff.2 ⟨Iso.refl _, (Category.comp_id _).trans ?_⟩
  apply (a.torsor.isPullback_pullbackFst f).hom_ext
  · refine ((changeTriv g a).pullback_triv_fst f f' w).trans ?_
    change f' ≫ lift a.triv g⁻¹ ≫ a.torsor.act = (lift (a.pullback f f' w).triv (f' ≫ g)⁻¹ ≫
      (a.torsor.pullback f).act) ≫ a.torsor.pullbackFst f
    rw [Category.assoc, a.torsor.act_pullbackFst, comp_lift_assoc, comp_lift_assoc, lift_fst_assoc,
      lift_snd, a.pullback_triv_fst, GrpObj.comp_inv]
  · exact ((changeTriv g a).pullback f f' w).triv_proj.trans
      (changeTriv (f' ≫ g) (a.pullback f f' w)).triv_proj.symm

end Trivialisation

variable {k : Type u} [CommRing k] {B : Type u} [CommRing B] [Algebra k B] {R : Type u}
  [CommRing R] [Algebra k R] {X : Over (Spec (CommRingCat.of k))}
  (j : (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of k)) ⟶ X)

/-- The centre of a formal coordinate `α` of the open `j : Spec B → X`, as a point of `X` over
`Spec R`: the value of `α` at `t = 0`. -/
def centrePoint (α : formalCoordinates k B R) :
    (Spec (CommRingCat.of R)).asOver (Spec (CommRingCat.of k)) ⟶ X :=
  algHomEquivSpec (centre α) ≫ j

/-- The punctured disc `Spec R((t)) → X × Spec R` of a formal coordinate. -/
def puncturedDiscPoint (α : formalCoordinates k B R) :
    puncturedDiscOver k R ⟶ X ⊗ (Spec (CommRingCat.of R)).asOver (Spec (CommRingCat.of k)) :=
  lift (algHomEquivSpec ((LaurentSeries.ofPowerSeriesAlgHom k R).comp α.1) ≫ j)
    (algHomEquivSpec ((LaurentSeries.ofPowerSeriesAlgHom k R).comp
      ((Algebra.ofId R R⟦X⟧).restrictScalars k)))

theorem puncturedDiscPoint_fst (α : formalCoordinates k B R) :
    puncturedDiscPoint j α ≫ fst _ _ =
      algHomEquivSpec ((LaurentSeries.ofPowerSeriesAlgHom k R).comp α.1) ≫ j :=
  lift_fst _ _

theorem puncturedDiscPoint_snd (α : formalCoordinates k B R) :
    puncturedDiscPoint j α ≫ snd _ _ = algHomEquivSpec
      ((LaurentSeries.ofPowerSeriesAlgHom k R).comp ((Algebra.ofId R R⟦X⟧).restrictScalars k)) :=
  lift_snd _ _

/-- Points of `X` over `Spec R` that agree modulo nilpotents have the same graph, as a set. -/
theorem range_graph_eq {x y : (Spec (CommRingCat.of R)).asOver (Spec (CommRingCat.of k)) ⟶ X}
    (h : algHomEquivSpec (Ideal.Quotient.mkₐ k (nilradical R)) ≫ x =
      algHomEquivSpec (Ideal.Quotient.mkₐ k (nilradical R)) ≫ y) :
    Set.range (lift x (𝟙 _)).left = Set.range (lift y (𝟙 _)).left := by
  have hs : Function.Surjective (algHomEquivSpec (Ideal.Quotient.mkₐ k (nilradical R))).left :=
    (PrimeSpectrum.comap_quotientMk_bijective_of_le_nilradical le_rfl).surjective
  have key : ∀ z : (Spec (CommRingCat.of R)).asOver (Spec (CommRingCat.of k)) ⟶ X,
      Set.range (lift z (𝟙 _)).left = Set.range
        (algHomEquivSpec (Ideal.Quotient.mkₐ k (nilradical R)) ≫ lift z (𝟙 _)).left := fun z => by
    rw [Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hs.range_eq,
      Set.image_univ]
  rw [key, key, comp_lift, comp_lift, h]

variable [IsSeparated X.hom]

/-- The punctured disc does not meet the graph of the centre. -/
theorem puncturedDiscPoint_mem [IsOpenImmersion j.left] (α : formalCoordinates k B R)
    (d : (puncturedDiscOver k R).left) :
    (puncturedDiscPoint j α).left d ∈ graphsComplementOpens fun _ : Unit => centrePoint j α := by
  rw [mem_graphsComplementOpens]
  rintro - ⟨s, hs⟩
  let r := lift (centrePoint j α) (𝟙 _)
  have hr : r.left s = (puncturedDiscPoint j α).left d := hs
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback d s hr.symm
  let w := (pullback (puncturedDiscPoint j α).left r.left).fromSpecResidueField z
  let θ := Spec.preimage (w ≫ pullback.fst _ _)
  have hθ : Spec.map θ = w ≫ pullback.fst (puncturedDiscPoint j α).left r.left :=
    Spec.map_preimage _
  have h : Spec.map θ ≫ (puncturedDiscPoint j α).left = (w ≫ pullback.snd _ _) ≫ r.left := by
    rw [hθ, Category.assoc, pullback.condition, Category.assoc]
  have h1 := congrArg (· ≫ (fst X _).left) h
  have h2 := congrArg (· ≫ (snd X _).left) h
  simp only [Category.assoc, ← Over.comp_left, puncturedDiscPoint_fst, puncturedDiscPoint_snd]
    at h1 h2
  simp only [r, lift_fst, lift_snd, Over.id_left, Category.comp_id] at h1 h2
  rw [← Category.assoc w, ← h2] at h1
  have h3 : Spec.map θ ≫
      (algHomEquivSpec ((LaurentSeries.ofPowerSeriesAlgHom k R).comp α.1)).left =
      (Spec.map θ ≫ (algHomEquivSpec ((LaurentSeries.ofPowerSeriesAlgHom k R).comp
        ((Algebra.ofId R R⟦X⟧).restrictScalars k))).left) ≫ (algHomEquivSpec (centre α)).left :=
    (cancel_mono j.left).1 ((Category.assoc _ _ _).trans (h1.trans (Category.assoc _ _ _).symm))
  have h4 : CommRingCat.ofHom ((LaurentSeries.ofPowerSeriesAlgHom k R).comp α.1).toRingHom ≫ θ =
      CommRingCat.ofHom (centre α).toRingHom ≫ CommRingCat.ofHom
        ((LaurentSeries.ofPowerSeriesAlgHom k R).comp
          ((Algebra.ofId R R⟦X⟧).restrictScalars k)).toRingHom ≫ θ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, Spec.map_comp]
    exact h3
  exact not_forall_map_eq α θ.hom fun b => congrArg (fun f => f.hom b) h4

/-- `Aut O(R)` does not change the complement of the graph of the centre. -/
theorem graphsComplementOpens_coordAutSMul (φ : LaurentSeries.coordAut R)
    (α : formalCoordinates k B R) :
    (graphsComplementOpens fun _ : Unit => centrePoint j (coordAutSMul k B R φ α)) =
      graphsComplementOpens fun _ : Unit => centrePoint j α := by
  have h : algHomEquivSpec (Ideal.Quotient.mkₐ k (nilradical R)) ≫
      centrePoint j (coordAutSMul k B R φ α) =
        algHomEquivSpec (Ideal.Quotient.mkₐ k (nilradical R)) ≫ centrePoint j α := by
    rw [centrePoint, centrePoint, ← algHomEquivSpec_comp_assoc, ← algHomEquivSpec_comp_assoc]
    congr 2
    exact AlgHom.ext fun b => Ideal.Quotient.eq.2 (infinitesimallyClose_centre φ α b)
  ext y
  refine (mem_graphsComplementOpens _ _).trans (Iff.trans ?_ (mem_graphsComplementOpens _ _).symm)
  exact forall_congr' fun _ => not_congr (Set.ext_iff.1 (range_graph_eq h) y)

/-- The complement `(X × Spec R) ∖ Γ_α` of the graph of the centre of a formal coordinate. -/
abbrev offCentre (α : formalCoordinates k B R) : Over (Spec (CommRingCat.of k)) :=
  graphsComplement fun _ : Unit => centrePoint j α

/-- The inclusion of the complement of the graph of the centre in `X × Spec R`. -/
abbrev offCentreι (α : formalCoordinates k B R) :
    offCentre j α ⟶ X ⊗ (Spec (CommRingCat.of R)).asOver (Spec (CommRingCat.of k)) :=
  graphsComplementι fun _ : Unit => centrePoint j α

variable {j} in
/-- The inclusion of the complements of two centres with the same graph. -/
def offCentreHom {α β : formalCoordinates k B R}
    (h : (graphsComplementOpens fun _ : Unit => centrePoint j α) =
      graphsComplementOpens fun _ : Unit => centrePoint j β) : offCentre j α ⟶ offCentre j β :=
  Over.homMk (Scheme.homOfLE _ h.le) (Scheme.homOfLE_ι_assoc _ _ _)

variable {j} in
omit [IsSeparated X.hom] in
@[reassoc]
theorem offCentreHom_ι {α β : formalCoordinates k B R}
    (h : (graphsComplementOpens fun _ : Unit => centrePoint j α) =
      graphsComplementOpens fun _ : Unit => centrePoint j β) :
    offCentreHom h ≫ offCentreι j β = offCentreι j α :=
  Over.OverMorphism.ext (Scheme.homOfLE_ι _ h.le)

variable [IsOpenImmersion j.left]

/-- The restriction `α' : Spec R((t)) → (X × Spec R) ∖ Γ_α` of a formal coordinate `α` to the
punctured disc. -/
def puncturedCoordinate (α : formalCoordinates k B R) : puncturedDiscOver k R ⟶ offCentre j α :=
  have h : Set.range (puncturedDiscPoint j α).left ⊆ Set.range (offCentreι j α).left := by
    rintro _ ⟨d, rfl⟩
    exact (Set.ext_iff.1 (Scheme.Opens.range_ι _) _).2 (puncturedDiscPoint_mem j α d)
  Over.homMk (IsOpenImmersion.lift (offCentreι j α).left (puncturedDiscPoint j α).left h) (by
    rw [← Over.w (offCentreι j α), IsOpenImmersion.lift_fac_assoc, Over.w])

@[reassoc]
theorem puncturedCoordinate_ι (α : formalCoordinates k B R) :
    puncturedCoordinate j α ≫ offCentreι j α = puncturedDiscPoint j α :=
  Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)

variable (k) in
/-- An automorphism of `R((t))` over `R`, as a map of `k`-algebras. -/
def laurentAlgHom (φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : R⸨X⸩ →ₐ[k] R⸨X⸩ :=
  { (φ : R⸨X⸩ →+* R⸨X⸩) with
    commutes' := fun c => by
      have t : algebraMap k R⸨X⸩ c = algebraMap R R⸨X⸩ (algebraMap k R c) := by
        rw [HahnSeries.algebraMap_apply', HahnSeries.algebraMap_apply',
          PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply]
        simp only [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, Algebra.algebraMap_self,
          RingHomCompTriple.comp_apply]
      change φ (algebraMap k _ c) = _
      rw [t]
      exact φ.commutes _ }

variable (k) in
/-- The automorphism of the punctured disc given by `φ ∈ Aut O(R)`. -/
def discAut (φ : LaurentSeries.coordAut R) : puncturedDiscOver k R ⟶ puncturedDiscOver k R :=
  algHomEquivSpec (laurentAlgHom k φ.1)

theorem discAut_one : discAut k (1 : LaurentSeries.coordAut R) = 𝟙 _ :=
  algHomEquivSpec_id

theorem discAut_mul (φ ψ : LaurentSeries.coordAut R) :
    discAut k (φ * ψ) = discAut k φ ≫ discAut k ψ :=
  algHomEquivSpec_comp (laurentAlgHom k φ.1) (laurentAlgHom k ψ.1)

theorem discAut_comp_loopSection (H : Type u) [CommRing H] [HopfAlgebra k H]
    (φ : LaurentSeries.coordAut R) (g : LoopGroup k H R) :
    discAut k φ ≫ loopSection k H (.of k R) g = loopSection k H (.of k R) (loopAut k H R φ g) :=
  (algHomEquivSpec_comp (laurentAlgHom k φ.1) g.val.ofConv).symm

omit [IsOpenImmersion j.left] [IsSeparated X.hom] in
theorem discAut_comp_puncturedDiscPoint (φ : LaurentSeries.coordAut R)
    (α : formalCoordinates k B R) :
    discAut k φ ≫ puncturedDiscPoint j α = puncturedDiscPoint j (coordAutSMul k B R φ α) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, puncturedDiscPoint_fst, puncturedDiscPoint_fst]
    refine (algHomEquivSpec_comp_assoc _ _ _).symm.trans ?_
    congr 2
    exact AlgHom.ext fun b => (ofPowerSeries_coordAutSMul φ α b).symm
  · rw [Category.assoc, puncturedDiscPoint_snd, puncturedDiscPoint_snd]
    refine (algHomEquivSpec_comp _ _).symm.trans ?_
    congr 1
    exact AlgHom.ext fun r => (φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩).commutes r

theorem discAut_comp_puncturedCoordinate (φ : LaurentSeries.coordAut R)
    (α : formalCoordinates k B R) :
    discAut k φ ≫ puncturedCoordinate j α = puncturedCoordinate j (coordAutSMul k B R φ α) ≫
      offCentreHom (graphsComplementOpens_coordAutSMul j φ α) := by
  apply graphsComplement.hom_ext
  rw [Category.assoc, Category.assoc, offCentreHom_ι, puncturedCoordinate_ι, puncturedCoordinate_ι,
    discAut_comp_puncturedDiscPoint]

variable (H : Type u) [CommRing H] [HopfAlgebra k H]

variable (R) in
/-- A point of `M^(R)` for a group `G = Spec H` and a scheme `X`, over the affine open
`j : Spec B → X`: a formal coordinate `α : Spec R⟦t⟧ → Spec B` and the isomorphism class of a pair
`(F', γ')` of a `G`-torsor on the complement `(X × Spec R) ∖ Γ_α` of the graph of `α(0)` and a
section of it over the punctured disc `Spec R((t))`.

The source has a smooth curve `X` and describes `M^(R)` first by triples `(α, F, γ)` of a torsor `F`
on all of `X × Spec R` and a section `γ` over the disc `Spec R⟦t⟧`; the theorem of Beauville and
Laszlo, which is not proved here, makes these the triples `(α, F', γ')`, for which the action of
`G(R((t)))` is defined. Coordinates that do not factor through an affine open are left out.
See more: beilinson-drinfeld-hitchin, §2.8.4, unnumbered.
Catalogue: rt-con-precise-action-aut-o-g-m. -/
structure LevelBundle where
  /-- The formal coordinate `α`. -/
  coord : formalCoordinates k B R
  /-- The class of `(F', γ')`. -/
  bundle : TrivialisedTorsor.Class ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
    (puncturedCoordinate j coord)

namespace LevelBundle

variable {j H}

/-- Two points of `M^(R)` are equal when one trivialised torsor pulls back to both of them, over
complements with the same graph. -/
theorem mk_eq {α β δ : formalCoordinates k B R} (h : α = β)
    {c : TrivialisedTorsor.Class ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      (puncturedCoordinate j δ)}
    {f : offCentre j α ⟶ offCentre j δ} {f' : offCentre j β ⟶ offCentre j δ}
    {g g' : puncturedDiscOver k R ⟶ puncturedDiscOver k R} {w w'}
    (hf : f ≫ offCentreι j δ = offCentreι j α) (hf' : f' ≫ offCentreι j δ = offCentreι j β)
    (hg : g = g') {u u' : puncturedDiscOver k R ⟶
      (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))} (hu : u = u') :
    mk α (u • c.pullback f g w) = mk β (u' • c.pullback f' g' w') := by
  subst h hg hu
  obtain rfl : f = f' := graphsComplement.hom_ext (hf.trans hf'.symm)
  rfl

/-- The action of a loop `g` and an automorphism `φ` on `M^(R)`: the triple `(α, F', γ')` goes to
`(α ∘ φ, F', (γ' ∘ φ) g⁻¹)`. -/
def act (g : LoopGroup k H R) (φ : LaurentSeries.coordAut R) (m : LevelBundle R j H) :
    LevelBundle R j H :=
  ⟨coordAutSMul k B R φ m.coord, loopSection k H (.of k R) g •
    m.bundle.pullback (offCentreHom (graphsComplementOpens_coordAutSMul j φ m.coord)) (discAut k φ)
      (discAut_comp_puncturedCoordinate j φ m.coord)⟩

theorem act_mk (g : LoopGroup k H R) (φ : LaurentSeries.coordAut R) (α : formalCoordinates k B R)
    (c : TrivialisedTorsor.Class ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      (puncturedCoordinate j α)) :
    act g φ ⟨α, c⟩ = ⟨coordAutSMul k B R φ α, loopSection k H (.of k R) g •
      c.pullback (offCentreHom (graphsComplementOpens_coordAutSMul j φ α)) (discAut k φ)
        (discAut_comp_puncturedCoordinate j φ α)⟩ :=
  rfl

theorem act_one (m : LevelBundle R j H) : act 1 1 m = m := by
  obtain ⟨α, c⟩ := m
  have h : loopSection k H (.of k R) 1 = 1 := algHomEquivSpec_one
  rw [act_mk]
  refine (mk_eq (c := c) (coordAutSMul_one α) (offCentreHom_ι _) (f' := 𝟙 _) (Category.id_comp _)
    discAut_one (w' := by rw [Category.id_comp, Category.comp_id]) h).trans ?_
  rw [one_smul, TrivialisedTorsor.Class.pullback_id]

theorem act_mul (g g' : LoopGroup k H R) (φ φ' : LaurentSeries.coordAut R)
    (m : LevelBundle R j H) :
    act (g * loopAut k H R φ g') (φ * φ') m = act g φ (act g' φ' m) := by
  obtain ⟨α, c⟩ := m
  rw [act_mk g' φ' α c, act_mk, act_mk, pullback_smul, TrivialisedTorsor.Class.pullback_pullback,
    ← mul_smul]
  refine mk_eq (coordAutSMul_mul φ φ' α) (offCentreHom_ι _)
    (by rw [Category.assoc, offCentreHom_ι, offCentreHom_ι]) (discAut_mul φ φ') ?_
  rw [loopSection_mul, discAut_comp_loopSection]

instance : MulAction (LoopGroup k H R ⋊[loopAut k H R] LaurentSeries.coordAut R)
    (LevelBundle R j H) where
  smul s := act s.left s.right
  one_smul := act_one
  mul_smul s s' := act_mul s.left s'.left s.right s'.right

end LevelBundle

variable (R) in
/-- The set `M^(R)` with the action of `Aut O(R) ⋉ G(R((t)))`: a loop `g` changes the section `γ'`
of `(α, F', γ')` to `γ' g⁻¹` over the same `α`, and `φ ∈ Aut O(R)` composes `α` and `γ'` with `φ`.
See more: beilinson-drinfeld-hitchin, §2.8.4, unnumbered.
Catalogue: rt-con-precise-action-aut-o-g-m. -/
def levelBundles : CoordinateLoopAction k B H R where
  M := LevelBundle R j H
  coord := LevelBundle.coord
  coord_inl _ m := coordAutSMul_one m.coord
  coord_inr φ m := ofPowerSeries_coordAutSMul φ m.coord

end ComplementaryLemmas
