/-
Tests for Barrett's isomorphism between the skein modules with parameters `A` and `-A`.
-/
import Canon.Published2.SkeinSign.Isomorphism
import Canon.Lemmas.Links2.SkeinSign.Converse
import Canon.Lemmas.Skein.ChartCircle
import Canon.Lemmas.Skein.Kink.Triple
import Canon.Lemmas.Skein.LinkingSign.Sign
import Canon.Skein.BarrettHom
import Canon.Skein.SpinMonodromy
import Canon.Surface.Torus

/-!
# Tests for Barrett's isomorphism

* Values: the class of a framed link goes to its sign for the spin structure times its class,
  whatever bands sweep out the link, and no other linear map has these values; the inverse has the
  same signs, and the empty link is fixed.
* The theorem: every connected oriented 3-manifold has a spin structure, so it has such an
  isomorphism.
* On a connected manifold two spin structures give the same isomorphism exactly when they are
  isomorphic, and the torus has two with different isomorphisms of skein algebras.
* In `ℝ³` the class of the kink, the trivial knot with one twist of its framing, is sent to its
  opposite.
* On a surface: the value on a framed knot in terms of its monodromy, the value on curves, and the
  Barrett homomorphism of a spin structure.
-/

namespace Published2.SkeinSign.IsomorphismSanity

open scoped Manifold ContDiff
open Module Skein Manifold Published2.Links.FrameSign

noncomputable section

section Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M} (R : Type*) [CommRing R] (A : Rˣ)
  (hE : finrank ℝ E = 3) (σ σ' : RigidSpinStructure o)

/-- The class of a framed link is sent to its sign times its class. -/
theorem moduleEquiv_mk (L : FramedLink I M) : moduleEquiv hE σ R A (SkeinModule.mk o R A L) =
    ((σ.sign L : ℤ) : R) • SkeinModule.mk o R (-A) L :=
  have h := σ.isSignFunction_sign hE.symm
  SkeinModule.signMap_mk o R A σ.sign h.eq_of_isotopic h.eq_neg_of_smoothing h.eq_of_trivialUnion
    (-A) rfl L

/-- The sign can be read on any bands that sweep out the link. -/
theorem moduleEquiv_mk_of_isLinkSign {L : FramedLink I M} {n : ℕ} {b : Fin n → ℝ × ℝ → M} {ε : ℤˣ}
    (hL : (L : Set M) = bandSet b) (hε : σ.IsLinkSign b ε) :
    moduleEquiv hE σ R A (SkeinModule.mk o R A L) = ((ε : ℤ) : R) • SkeinModule.mk o R (-A) L := by
  rw [moduleEquiv_mk, (RigidSpinStructure.isLinkSign_iff_eq_sign hE.symm hε.1 hL ε).1 hε]

/-- On a connected manifold the signs are those for the class of the spin structure. -/
theorem moduleEquiv_mk_of_isSpinSign [ConnectedSpace M] {p₀ : OrientedFrameBundle o}
    {L : FramedLink I M} {n : ℕ} {b : Fin n → ℝ × ℝ → M} {ε : ℤˣ}
    (hL : (L : Set M) = bandSet b) (hε : IsSpinSign (σ.spinStructure p₀) b ε) :
    moduleEquiv hE σ R A (SkeinModule.mk o R A L) = ((ε : ℤ) : R) • SkeinModule.mk o R (-A) L :=
  moduleEquiv_mk_of_isLinkSign R A hE σ hL ((RigidSpinStructure.isLinkSign_iff_isSpinSign p₀).2 hε)

/-- The isomorphism is the only linear map with these values. -/
theorem eq_moduleEquiv (φ : SkeinModule o R A →ₗ[R] SkeinModule o R (-A))
    (hφ : ∀ L, φ (SkeinModule.mk o R A L) = ((σ.sign L : ℤ) : R) • SkeinModule.mk o R (-A) L) :
    φ = moduleEquiv hE σ R A :=
  SkeinModule.hom_ext _ _ _ fun L => (hφ L).trans (moduleEquiv_mk R A hE σ L).symm

/-- The inverse has the same signs. -/
theorem moduleEquiv_symm_mk (L : FramedLink I M) :
    (moduleEquiv hE σ R A).symm (SkeinModule.mk o R (-A) L) =
      ((σ.sign L : ℤ) : R) • SkeinModule.mk o R A L := by
  rw [LinearEquiv.symm_apply_eq, map_smul, moduleEquiv_mk, smul_smul, ← Int.cast_mul,
    ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_smul]

/-- The class of the empty link is sent to itself. -/
theorem moduleEquiv_mk_empty :
    moduleEquiv hE σ R A (SkeinModule.mk o R A ∅) = SkeinModule.mk o R (-A) ∅ := by
  rw [moduleEquiv_mk, RigidSpinStructure.sign_empty hE.symm, Units.val_one, Int.cast_one, one_smul]

include hE in
/-- **Barrett's theorem**: every connected oriented 3-manifold has a spin structure, so there is an
isomorphism of the skein modules with parameters `A` and `-A` that sends the class of every framed
link to its sign times its class. -/
theorem exists_linearEquiv [ConnectedSpace M] [SecondCountableTopology M]
    (o : Manifold.Orientation I M) :
    ∃ (σ : RigidSpinStructure o) (φ : SkeinModule o R A ≃ₗ[R] SkeinModule o R (-A)),
      ∀ L, φ (SkeinModule.mk o R A L) = ((σ.sign L : ℤ) : R) • SkeinModule.mk o R (-A) L := by
  obtain ⟨s, h₁, h₂, h₃, h₄⟩ := exists_sign_framedLink o hE
  obtain ⟨p₀, ⟨σ₀⟩⟩ := exists_spinStructure hE.symm (o := o) (s := s) ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨σ, -⟩ := RigidSpinStructure.exists_eq_spinStructure σ₀
  exact ⟨σ, moduleEquiv hE σ R A, moduleEquiv_mk R A hE σ⟩

variable {σ σ'} in
/-- The isomorphism determines the signs, here over the field with three elements at `A = 1`. -/
theorem sign_eq_of_moduleEquiv_eq [ConnectedSpace M]
    (h : moduleEquiv hE σ (ZMod 3) 1 = moduleEquiv hE σ' (ZMod 3) 1) :
    (σ.sign : FramedLink I M → ℤˣ) = σ'.sign := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  obtain ⟨T, hT⟩ := FramedLink.exists_linearMap_characterValue o x 1
  refine funext fun L => FramedLink.units_eq_of_cast_zmod_three_eq ?_
  have hL : T (SkeinModule.mk _ _ (-1) L) = 1 := by
    obtain ⟨n, c, γ, hc, hγ⟩ := L.exists_hasCores_forall_representsLoop x
    rw [hT, hc.characterValue_eq hγ]
    simp
  have e := congrArg T (LinearEquiv.congr_fun h (SkeinModule.mk _ _ 1 L))
  rwa [moduleEquiv_mk, moduleEquiv_mk, map_smul, map_smul, hL, smul_eq_mul, smul_eq_mul, mul_one,
    mul_one] at e

/-- **The isomorphism determines the spin structure.** On a connected manifold two spin structures
give the same isomorphism, here over the field with three elements at `A = 1`, exactly when they are
isomorphic. -/
theorem moduleEquiv_eq_iff [ConnectedSpace M] :
    moduleEquiv hE σ (ZMod 3) 1 = moduleEquiv hE σ' (ZMod 3) 1 ↔ σ.IsPullback id σ' ∅ := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (hE ▸ three_pos)
  obtain ⟨p₀, -⟩ := OrientedFrameBundle.exists_proj_eq o (hE ▸ three_pos) x
  rw [RigidSpinStructure.isPullback_id_empty_iff_spinStructure_eq (p₀ := p₀)]
  constructor
  · intro h
    refine eq_of_spinSign_eq hE.symm fun L => ?_
    rw [spinSign_spinStructure hE.symm, spinSign_spinStructure hE.symm,
      sign_eq_of_moduleEquiv_eq hE h]
  · intro h
    have e : (σ.sign : FramedLink I M → ℤˣ) = σ'.sign := by
      rw [← spinSign_spinStructure hE.symm (p₀ := p₀), h, spinSign_spinStructure hE.symm]
    exact LinearEquiv.toLinearMap_injective
      (eq_moduleEquiv _ _ hE σ' _ fun L => (moduleEquiv_mk _ _ hE σ L).trans (by rw [e]))

open Skein.Kink in
/-- In `ℝ³` the class of the kink, the trivial knot with one twist of its framing, is sent to its
opposite. -/
theorem moduleEquiv_mk_kink (σ : RigidSpinStructure (Manifold.Orientation.euclidean 3)) :
    moduleEquiv finrank_euclideanSpace_fin σ R A (SkeinModule.mk _ R A kink) =
      -SkeinModule.mk _ R (-A) kink := by
  have h3 : 3 = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := finrank_euclideanSpace_fin.symm
  have h := (RigidSpinStructure.sign_skeinTriple (σ := σ) h3 isSkeinTriple_kink).2
  rw [RigidSpinStructure.sign_eq_of_isotopic h3 isotopic_kinkInfty,
    RigidSpinStructure.sign_trivialUnion h3 isTrivialUnion_roundRing,
    RigidSpinStructure.sign_empty h3] at h
  rw [moduleEquiv_mk, neg_eq_iff_eq_neg.1 h.symm]
  simp

end Module

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : Manifold.Orientation I F} (R : Type*) [CommRing R] (A : Rˣ) (hE : finrank ℝ E = 2)
  (σ : RigidSpinStructure (thickenedOrientation o))

/-- The isomorphism of skein algebras has the values of the isomorphism of skein modules. -/
theorem algebraEquiv_apply (hE' : finrank ℝ (E × ℝ) = 3) (x : SkeinAlgebra o R A) :
    algebraEquiv hE σ R A x = moduleEquiv hE' σ R A x :=
  rfl

omit [T2Space F] in
/-- The homomorphisms that `σ` gives on based loops of frames are a spin structure in the sense of
the monodromy of framed knots. -/
theorem exists_isSpinMonodromy_spinStructure [ConnectedSpace F] :
    ∃ ξ : IsSpinMonodromy.SpinStructure (thickenedOrientation o),
      ∀ (p : OrientedFrameBundle (thickenedOrientation o)) (γ : Path p p),
        ξ.1 p (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = σ.toFun γ := by
  refine ⟨⟨fun p => (σ.spinStructure p).1, fun p q γ g => ?_, fun p => (σ.spinStructure p).2⟩,
    fun _ _ => rfl⟩
  obtain ⟨φ, hφ⟩ := FundamentalGroup.exists_representsLoop_self g
  exact (RigidSpinStructure.spinStructure_apply_of_representsLoop
    ((FundamentalGroup.representsLoop_mulEquivOfPath_iff γ).2 hφ)).trans
      (RigidSpinStructure.spinStructure_apply_of_representsLoop hφ).symm

/-- The class of a framed knot `K` with monodromy `s` is sent to `(-1) ^ (1 + s)` times its class,
where the monodromy is read on the homomorphisms that `σ` gives on based loops of frames. -/
theorem algebraEquiv_mk_of_isSpinMonodromy
    {ξ : IsSpinMonodromy.SpinStructure (thickenedOrientation o)}
    (hξ : ∀ (p : OrientedFrameBundle (thickenedOrientation o)) (γ : Path p p),
      ξ.1 p (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = σ.toFun γ)
    {b : ℝ × ℝ → F × ℝ} {s : ZMod 2} (hs : IsSpinMonodromy ξ b s)
    {K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hK : (K : Set (F × ℝ)) = bandSet fun _ : Fin 1 => b) :
    algebraEquiv hE σ R A (SkeinModule.mk _ R A K) =
      (-1 : R) ^ (1 + s.val) • SkeinModule.mk _ R (-A) K := by
  obtain ⟨hb, h, φ, hφ, hval⟩ := hs
  have hσ : σ.IsLinkSign (fun _ : Fin 1 => b) ((-1) ^ (1 + s.val)) :=
    ⟨hb, h, fun _ => φ, fun _ => hφ, by rw [Fin.prod_univ_one, ← hξ, hval, pow_add, pow_one,
      neg_one_mul]⟩
  refine (moduleEquiv_mk_of_isLinkSign R A h.symm σ hK hσ).trans ?_
  push_cast
  rfl

/-- The class of a system of simple closed curves `C` is sent to the sign of the vertical framed
link `K` over `C` times the class of `C`. -/
theorem algebraEquiv_curveClass {C : Set F} {K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hK : (K : Set (F × ℝ)) = C ×ˢ Set.Icc (-1 : ℝ) 1) :
    algebraEquiv hE σ R A (curveClass o R A C) =
      ((σ.sign K : ℤ) : R) • curveClass o R (-A) C := by
  rw [curveClass_eq_mk_of_coe_eq o R A hK, curveClass_eq_mk_of_coe_eq o R (-A) hK]
  exact moduleEquiv_mk R A (by simp [hE]) σ K

/-- The sign of a finite disjoint union is the product of the signs. -/
private theorem sign_iUnion {ι : Type*} {s : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) → ℤˣ}
    (hs : IsSignFunction (thickenedOrientation o) s)
    (K : ι → FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (hd : Pairwise fun i j => Disjoint (K i : Set (F × ℝ)) (K j : Set (F × ℝ))) (t : Finset ι) :
    ∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ), (L : Set (F × ℝ)) = ⋃ i ∈ t, (K i : Set (F × ℝ)) ∧
      s L = ∏ i ∈ t, s (K i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨∅, by simp, left_eq_mul.1 (hs.eq_mul_of_union ∅ ∅ ∅ (by simp) (by simp))⟩
  | insert i t hi ih =>
    obtain ⟨L, hL, hsL⟩ := ih
    have hdL : Disjoint (K i : Set (F × ℝ)) (L : Set (F × ℝ)) := by
      rw [hL, Set.disjoint_iUnion₂_right]
      exact fun j hj => hd fun h => hi (h ▸ hj)
    refine ⟨(K i).union L, ?_, ?_⟩
    · rw [FramedLink.coe_union hdL, hL, Finset.set_biUnion_insert]
    · rw [hs.eq_mul_of_union _ _ _ hdL (FramedLink.coe_union hdL), hsL, Finset.prod_insert hi]

open Manifold.PuncturedTangentBundle in
/-- **The Barrett homomorphism of a spin structure.** If the vertical band over every simple closed
curve `γ` of the surface has the sign `-ξ(γ)`, for the value `ξ(γ)` of a spin structure `ξ` on the
tangent lift of `γ`, then the isomorphism at `A = 1` is the Barrett homomorphism of `ξ`. -/
theorem isBarrettHom_algebraEquiv [ConnectedSpace F] [Fact (finrank ℝ E = 2)]
    {v₀ : PuncturedTangentBundle I F} (ξ : Surface.SpinStructureB I F v₀)
    (hξ : ∀ γ : C(Circle, F), Function.Injective γ →
      ∀ (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
        (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0),
        (∀ z, I.IsInteriorPoint (γ z)) →
        ∀ K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
          (K : Set (F × ℝ)) = Set.range γ ×ˢ Set.Icc (-1 : ℝ) 1 →
          ∀ h : FundamentalGroup (PuncturedTangentBundle I F) v₀,
            FundamentalGroup.RepresentsLoop h (tangentLift γ hγ hreg) →
              σ.sign K = -ξ.toMonoidHom h) :
    IsBarrettHom o ξ (algebraEquiv hE σ R 1 : SkeinAlgebra o R 1 →ₐ[R] SkeinAlgebra o R (-1)) := by
  intro k γ hinj hdisj hγ hreg hint h hh
  have hK (i) := coe_ofSet_range_prod_Icc (γ i) (hinj i) (hγ i) (hreg i) (hint i)
    (by norm_num : (-1 : ℝ) < 1)
  have hd : Pairwise fun i j => Disjoint
      (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) (Set.range (γ i) ×ˢ Set.Icc (-1 : ℝ) 1) : Set (F × ℝ))
      (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) (Set.range (γ j) ×ˢ Set.Icc (-1 : ℝ) 1) : Set (F × ℝ)) :=
    fun i j hij => by
      beta_reduce
      rw [hK i, hK j]
      exact Set.disjoint_left.2 fun p hp hq => Set.disjoint_left.1 (hdisj hij) hp.1 hq.1
  obtain ⟨L, hL, hsL⟩ := sign_iUnion (σ.isSignFunction_sign (by simp [hE])) _ hd Finset.univ
  have hL' : (L : Set (F × ℝ)) = (⋃ i, Set.range (γ i)) ×ˢ Set.Icc (-1 : ℝ) 1 := by
    simp only [hL, hK, Finset.mem_univ, Set.iUnion_true, Set.iUnion_prod_const]
  refine (algebraEquiv_curveClass R 1 hE σ hL').trans ?_
  congr 1
  have e (i) : σ.sign (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) (Set.range (γ i) ×ˢ Set.Icc (-1 : ℝ) 1)) =
      -ξ.toMonoidHom (h i) := hξ (γ i) (hinj i) (hγ i) (hreg i) (hint i) _ (hK i) _ (hh i)
  rw [hsL, Finset.prod_congr rfl fun i _ => e i]
  simp only [← neg_one_mul (ξ.toMonoidHom _), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  push_cast
  rfl

/-- **The isomorphism depends on the spin structure.** The thickened torus has two spin structures
with different isomorphisms of skein algebras. -/
theorem exists_algebraEquiv_ne :
    ∃ σ σ' : RigidSpinStructure (thickenedOrientation Surface.torusOrientation),
      algebraEquiv (by simp) σ (ZMod 3) 1 ≠ algebraEquiv (by simp) σ' (ZMod 3) 1 := by
  have hE : finrank ℝ ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ) = 3 := by simp
  obtain ⟨s, h₁, h₂, h₃, h₄⟩ := exists_sign_framedLink
    (thickenedOrientation Surface.torusOrientation) hE
  have hs := (isBarrettSign_iff hE.symm).2 ⟨h₁, h₂, h₃, h₄⟩
  -- the character that counts the turns in the first direction, and a link with one turn
  let f : C(Circle, (Circle × Circle) × ℝ) := ⟨fun z => ((z, 1), 0), by fun_prop⟩
  let q : C((Circle × Circle) × ℝ, Circle) := ⟨fun p => p.1.1, by fun_prop⟩
  let d : FundamentalGroup Circle 1 →* ℤˣ :=
    (zpowersHom ℤˣ (-1)).comp (Circle.fundamentalGroupEquiv 1).toMonoidHom
  obtain ⟨u, hu⟩ := FundamentalGroup.exists_representsLoop (f 1) f
  obtain ⟨L, c, hc, hγ⟩ := Skein.Homotopy.exists_hasCores_representsLoop
    (I := ((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) hE (f 1) fun _ : Fin 1 => u
  have hL : L.characterValue (f 1) (d.comp (FundamentalGroup.map q (f 1))) = -1 := by
    rw [hc.characterValue_eq hγ, Fin.prod_univ_one, MonoidHom.comp_apply, (hu.map q).map_eq d
      (FundamentalGroup.representsLoop_circleClass (ContinuousMap.id Circle))]
    change zpowersHom ℤˣ (-1) (Circle.fundamentalGroupEquiv 1
      (FundamentalGroup.circleClass (ContinuousMap.id Circle))) = -1
    rw [Circle.fundamentalGroupEquiv_circleClass_id]
    simp
  have ht := (hs.iff_exists_characterValue (f 1)).2 ⟨d.comp (FundamentalGroup.map q (f 1)),
    fun _ => rfl⟩
  obtain ⟨-, σ, hσ⟩ := isBarrettSign_iff_exists_sign.1 hs
  obtain ⟨-, σ', hσ'⟩ := isBarrettSign_iff_exists_sign.1 ht
  refine ⟨σ, σ', fun h => units_ne_neg_self (s L) ?_⟩
  have e := sign_eq_of_moduleEquiv_eq hE (LinearEquiv.ext fun x => AlgEquiv.congr_fun h x)
  have e' := congrFun (hσ.symm.trans (e.trans hσ')) L
  rwa [hL, mul_neg_one] at e'

end Algebra

end

end Published2.SkeinSign.IsomorphismSanity
