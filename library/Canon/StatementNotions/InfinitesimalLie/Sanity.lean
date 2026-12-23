import Canon.StatementNotions.InfinitesimalLie
import Canon.Lemmas.StatementNotions.InfinitesimalLie.TrivialFrames
import Mathlib.CategoryTheory.Conj

/-!
# Tests for the Lie algebra of the automorphism group of a point

* Multiples exist and are unique; one times `σ` is `σ`, and zero times `σ` is the identity.
* The bracket does not depend on the chosen pullback to the pairs of dual numbers, and it is
  antisymmetric.
* For the trivial vector bundle of rank two on the point, in the category of trivial bundles over
  all test schemes, an infinitesimal automorphism is a matrix `1 + ε A`. Its multiple by `a` is
  `1 + ε a A` and no other, and the bracket of `1 + ε A` and `1 + ε B` is `1 + ε (AB - BA)` and no
  other.
-/

noncomputable section

universe w v u

open CategoryTheory AlgebraicGeometry ClassicalLanglands

namespace StatementNotions.InfinitesimalLieSanity

variable {k : Type u} [Field k]

section General

variable {𝒳 : Type w} [Category.{v} 𝒳] {p : 𝒳 ⥤ Over (Spec (CommRingCat.of k))} {P : 𝒳}
  (t : TrivialDeformation (M := k) p P)

/-- Scaling `ε` does not move the base point. -/
theorem squareZeroMap_smul_comp (a : k) :
    squareZeroMap k (a • LinearMap.id (R := k) (M := k)) ≫ squareZeroToPoint k k =
      squareZeroToPoint k k :=
  Over.OverMorphism.ext (Over.w (squareZeroMap k (a • LinearMap.id (R := k) (M := k))))

/-- The closed point is fixed by scaling `ε`. -/
theorem squareZeroPoint_comp_smul (a : k) :
    squareZeroPoint k k ≫ squareZeroMap k (a • LinearMap.id (R := k) (M := k)) =
      squareZeroPoint k k := by
  refine Over.OverMorphism.ext ?_
  show Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => ?_))
  exact TrivSqZeroExt.fst_map _ x

/-- Every infinitesimal automorphism has exactly one multiple by a scalar. -/
theorem existsUnique_smul (a : k) (σ : t.toDeformation.infinitesimalAut) :
    ∃! τ, IsInfinitesimalSMul t a σ τ := by
  obtain ⟨σ, hσ, hσi⟩ := σ
  have := t.retraction_isStronglyCartesian
  have := t.retraction_isHomLift
  have := t.isHomLift
  have hd : p.obj t.obj = squareZeroBase k k :=
    IsHomLift.codomain_eq p (squareZeroPoint k k) t.incl
  let f := squareZeroMap k (a • LinearMap.id (R := k) (M := k))
  have hf : squareZeroToPoint k k = f ≫ squareZeroToPoint k k := (squareZeroMap_smul_comp a).symm
  let φ := Functor.IsStronglyCartesian.map p (squareZeroToPoint k k) t.retraction hf t.retraction
  have : p.IsHomLift f φ := Functor.IsStronglyCartesian.map_isHomLift p _ _ hf t.retraction
  have hφ : φ ≫ t.retraction = t.retraction := Functor.IsStronglyCartesian.fac p _ _ hf _
  have : p.IsStronglyCartesian (f ≫ squareZeroToPoint k k) (φ ≫ t.retraction) := by
    rw [← hf, hφ]; infer_instance
  have hφc : p.IsStronglyCartesian f φ :=
    Functor.IsStronglyCartesian.of_comp p (g := squareZeroToPoint k k) (ψ := t.retraction)
  have := hσ
  have : p.IsHomLift f (φ ≫ σ.hom) := IsHomLift.comp_lift_id_right p f φ σ.hom
  let τ := Functor.IsStronglyCartesian.map p f φ (Category.id_comp f).symm (φ ≫ σ.hom)
  have hτ : p.IsHomLift (𝟙 (squareZeroBase k k)) τ :=
    Functor.IsStronglyCartesian.map_isHomLift p _ _ _ _
  have : p.IsHomLift f (φ ≫ σ.inv) :=
    have := IsHomLift.lift_id_inv p (squareZeroBase k k) σ
    IsHomLift.comp_lift_id_right p f φ σ.inv
  let τ' := Functor.IsStronglyCartesian.map p f φ (Category.id_comp f).symm (φ ≫ σ.inv)
  have hτφ : τ ≫ φ = φ ≫ σ.hom := Functor.IsStronglyCartesian.fac p _ _ _ _
  have hτ'φ : τ' ≫ φ = φ ≫ σ.inv := Functor.IsStronglyCartesian.fac p _ _ _ _
  have : p.IsHomLift (𝟙 (squareZeroBase k k)) τ' :=
    Functor.IsStronglyCartesian.map_isHomLift p _ _ _ _
  have : p.IsHomLift (𝟙 (squareZeroBase k k)) (𝟙 t.obj) := IsHomLift.id hd
  let e : Aut t.obj := ⟨τ, τ',
    Functor.IsStronglyCartesian.ext p f φ (𝟙 _) (by
      rw [Category.assoc, hτ'φ, reassoc_of% hτφ, σ.hom_inv_id, Category.comp_id, Category.id_comp]),
    Functor.IsStronglyCartesian.ext p f φ (𝟙 _) (by
      rw [Category.assoc, hτφ, reassoc_of% hτ'φ, σ.inv_hom_id, Category.comp_id, Category.id_comp])⟩
  have hi : t.incl ≫ φ = t.incl := by
    have : p.IsHomLift (squareZeroPoint k k) (t.incl ≫ φ) := by
      rw [← squareZeroPoint_comp_smul (k := k) a]; infer_instance
    exact Functor.IsStronglyCartesian.ext p (squareZeroToPoint k k) t.retraction
      (squareZeroPoint k k) (by rw [Category.assoc, hφ])
  have hei : t.incl ≫ τ = t.incl := by
    exact Functor.IsStronglyCartesian.ext p f φ (squareZeroPoint k k)
      (by rw [Category.assoc, hτφ, reassoc_of% hi, hσi, hi])
  refine ⟨⟨e, hτ, hei⟩, ⟨φ, ‹_›, hφ, hτφ⟩, ?_⟩
  rintro ⟨χ, hχ, hχi⟩ ⟨ψ, hψ, hψr, hψc⟩
  have := hψ
  have := hχ
  have hψφ : ψ = φ := Functor.IsStronglyCartesian.ext p (squareZeroToPoint k k) t.retraction f
    (hψr.trans hφ.symm)
  rw [hψφ] at hψc
  exact Subtype.ext (Iso.ext (Functor.IsStronglyCartesian.ext p f φ (𝟙 _)
    (hψc.trans hτφ.symm)))

/-- One times an infinitesimal automorphism is itself. -/
theorem smul_one (σ : t.toDeformation.infinitesimalAut) : IsInfinitesimalSMul t 1 σ σ := by
  have h : squareZeroMap k ((1 : k) • LinearMap.id (R := k) (M := k)) = 𝟙 _ := by
    refine Over.OverMorphism.ext ?_
    show Spec.map _ = 𝟙 _
    rw [← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => by ext <;> simp))
  refine ⟨𝟙 t.obj, ?_, Category.id_comp _, by simp⟩
  rw [h]
  have := t.isHomLift
  exact IsHomLift.id (IsHomLift.codomain_eq p (squareZeroPoint k k) t.incl)

/-- Zero times an infinitesimal automorphism is the identity. -/
theorem smul_zero (σ : t.toDeformation.infinitesimalAut) : IsInfinitesimalSMul t 0 σ 1 := by
  have h : squareZeroMap k ((0 : k) • LinearMap.id (R := k) (M := k)) =
      squareZeroToPoint k k ≫ squareZeroPoint k k := by
    refine Over.OverMorphism.ext ?_
    show Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => by
      ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]))
  have := t.isHomLift
  have := t.retraction_isHomLift
  refine ⟨t.retraction ≫ t.incl, by rw [h]; infer_instance,
    by rw [Category.assoc, t.incl_retraction, Category.comp_id], ?_⟩
  show 𝟙 _ ≫ t.retraction ≫ t.incl = (t.retraction ≫ t.incl) ≫ σ.1.hom
  rw [Category.id_comp, Category.assoc, σ.2.2]

variable {t} in
/-- A map to the trivial deformation from a pullback of `P` is cartesian. -/
theorem isStronglyCartesian_of_retraction {D : 𝒳} {r : D ⟶ P} {φ : D ⟶ t.obj}
    {f : dualNumberPairBase k ⟶ squareZeroBase k k} (hr : p.IsStronglyCartesian (pairToPoint k) r)
    (hφ : p.IsHomLift f φ) (h : φ ≫ t.retraction = r) : p.IsStronglyCartesian f φ := by
  have := t.retraction_isStronglyCartesian
  have : p.IsStronglyCartesian (f ≫ squareZeroToPoint k k) (φ ≫ t.retraction) := by
    rw [h, Over.mkIdTerminal.hom_ext (f ≫ squareZeroToPoint k k) (pairToPoint k)]
    exact hr
  exact Functor.IsStronglyCartesian.of_comp p (g := squareZeroToPoint k k) (ψ := t.retraction)

variable {t} in
/-- The inverse image of an automorphism is carried along by an isomorphism of pullbacks. -/
theorem conjAut_eq {D D₀ : 𝒳} {r₀ : D₀ ⟶ P} (e : D ≅ D₀)
    {g : dualNumberPairBase k ≅ dualNumberPairBase k} (he : p.IsHomLift g.hom e.hom)
    {φ₀ : D₀ ⟶ t.obj} {f₀ : dualNumberPairBase k ⟶ squareZeroBase k k}
    (hr₀ : p.IsStronglyCartesian (pairToPoint k) r₀) (hφ₀ : p.IsHomLift f₀ φ₀)
    (h₀ : φ₀ ≫ t.retraction = r₀) {σ : t.obj ⟶ t.obj} {a : Aut D} {a₀ : Aut D₀}
    (ha : p.IsHomLift (𝟙 (dualNumberPairBase k)) a.hom)
    (hea : a.hom ≫ e.hom ≫ φ₀ = (e.hom ≫ φ₀) ≫ σ)
    (ha₀ : p.IsHomLift (𝟙 (dualNumberPairBase k)) a₀.hom) (hea₀ : a₀.hom ≫ φ₀ = φ₀ ≫ σ) :
    e.conjAut a = a₀ := by
  have := isStronglyCartesian_of_retraction hr₀ hφ₀ h₀
  have : p.IsHomLift (𝟙 (dualNumberPairBase k)) (e.conjAut a).hom := by
    have := IsHomLift.inv_lift_inv p g e
    have h : p.IsHomLift (g.inv ≫ 𝟙 _ ≫ g.hom) (e.inv ≫ a.hom ≫ e.hom) := inferInstance
    rw [Category.id_comp, g.inv_hom_id] at h
    exact h
  refine Iso.ext (Functor.IsStronglyCartesian.ext p f₀ φ₀ (𝟙 _) ?_)
  rw [hea₀]
  show (e.inv ≫ a.hom ≫ e.hom) ≫ φ₀ = _
  rw [Category.assoc, Category.assoc, hea, Category.assoc, e.inv_hom_id_assoc]

variable {t} in
/-- The bracket does not depend on the chosen pullback of `P` to `k[ε, ε']`: the commutator of the
inverse images of `σ` and `σ'` is that of `τ` on every other one. -/
theorem commutator_eq_of_bracket {σ σ' τ : t.toDeformation.infinitesimalAut}
    (h : IsInfinitesimalBracket t σ σ' τ) {D : 𝒳} {r : D ⟶ P} {φ φ' φ'' : D ⟶ t.obj} {a b c : Aut D}
    (hr : p.IsStronglyCartesian (pairToPoint k) r)
    (hφ : p.IsHomLift (pairToDualNumbers k (firstParameter k) (firstParameter_mul_self k)) φ)
    (hφ' : p.IsHomLift (pairToDualNumbers k (secondParameter k) (secondParameter_mul_self k)) φ')
    (hφ'' : p.IsHomLift (pairToDualNumbers k (firstParameter k * secondParameter k)
      (parameters_mul_self k)) φ'')
    (e : φ ≫ t.retraction = r) (e' : φ' ≫ t.retraction = r) (e'' : φ'' ≫ t.retraction = r)
    (ha : p.IsHomLift (𝟙 (dualNumberPairBase k)) a.hom) (hea : a.hom ≫ φ = φ ≫ σ.1.hom)
    (hb : p.IsHomLift (𝟙 (dualNumberPairBase k)) b.hom) (heb : b.hom ≫ φ' = φ' ≫ σ'.1.hom)
    (hc : p.IsHomLift (𝟙 (dualNumberPairBase k)) c.hom) (hec : c.hom ≫ φ'' = φ'' ≫ τ.1.hom) :
    a * b * a⁻¹ * b⁻¹ = c := by
  obtain ⟨D₀, r₀, φ₀, φ₀', φ₀'', a₀, b₀, c₀, hr₀, hφ₀, hφ₀', hφ₀'', e₀, e₀', e₀'', ha₀, hea₀, hb₀,
    heb₀, hc₀, hec₀, h₀⟩ := h
  have := t.retraction_isStronglyCartesian
  let i : D ≅ D₀ := Functor.IsCartesian.domainUniqueUpToIso p (pairToPoint k) r₀ r
  have hi : i.hom ≫ r₀ = r := Functor.IsCartesian.fac p (pairToPoint k) r₀ r
  have hil : p.IsHomLift (Iso.refl (dualNumberPairBase k)).hom i.hom :=
    Functor.IsCartesian.domainUniqueUpToIso_inv_isHomLift p (pairToPoint k) r₀ r
  have key {f : dualNumberPairBase k ⟶ squareZeroBase k k} {ψ : D ⟶ t.obj} {ψ₀ : D₀ ⟶ t.obj}
      (hψ : p.IsHomLift f ψ) (hψ₀ : p.IsHomLift f ψ₀) (h : ψ ≫ t.retraction = r)
      (h₀ : ψ₀ ≫ t.retraction = r₀) : ψ = i.hom ≫ ψ₀ := by
    have : p.IsHomLift f (i.hom ≫ ψ₀) := IsHomLift.comp_lift_id_left p f ψ₀ i.hom
    exact Functor.IsStronglyCartesian.ext p (squareZeroToPoint k k) t.retraction f
      (by rw [h, Category.assoc, h₀, hi])
  rw [key hφ hφ₀ e e₀] at hea
  rw [key hφ' hφ₀' e' e₀'] at heb
  rw [key hφ'' hφ₀'' e'' e₀''] at hec
  apply i.conjAut.injective
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, conjAut_eq i hil hr₀ hφ₀ e₀ ha hea ha₀ hea₀,
    conjAut_eq i hil hr₀ hφ₀' e₀' hb heb hb₀ heb₀, conjAut_eq i hil hr₀ hφ₀'' e₀'' hc hec hc₀ hec₀,
    h₀]

/-- The exchange of the two parameters. -/
def exchange : DualNumber (DualNumber k) →ₐ[k] DualNumber (DualNumber k) :=
  DualNumber.lift ⟨(pairHom (secondParameter k) (secondParameter_mul_self k), firstParameter k),
    firstParameter_mul_self k, fun _ => Commute.all (S := DualNumber (DualNumber k)) _ _⟩

theorem exchange_firstParameter : exchange (firstParameter k) = secondParameter k := by
  simp [exchange, firstParameter, DualNumber.lift_apply_apply]

theorem exchange_secondParameter : exchange (secondParameter k) = firstParameter k := by
  simp [exchange, secondParameter]

/-- Maps out of the pairs of dual numbers are determined by their values at the parameters. -/
theorem algHom_ext_pair {f g : DualNumber (DualNumber k) →ₐ[k] DualNumber (DualNumber k)}
    (h : f (firstParameter k) = g (firstParameter k))
    (h' : f (secondParameter k) = g (secondParameter k)) : f = g := by
  have h₁ : f.comp (TrivSqZeroExt.inlAlgHom k (DualNumber k) (DualNumber k)) =
      g.comp (TrivSqZeroExt.inlAlgHom k (DualNumber k) (DualNumber k)) := DualNumber.algHom_ext h
  refine DualNumber.algHom_ext' h₁ (LinearMap.ext fun a => ?_)
  show f (a • secondParameter k) = g (a • secondParameter k)
  rw [← TrivSqZeroExt.inl_mul_eq_smul, map_mul, map_mul, h']
  exact congrArg (· * _) (AlgHom.congr_fun h₁ a)

theorem exchange_exchange : exchange.comp exchange = AlgHom.id k (DualNumber (DualNumber k)) :=
  algHom_ext_pair (by simp [exchange_firstParameter, exchange_secondParameter])
    (by simp [exchange_firstParameter, exchange_secondParameter])

/-- The map of schemes that exchanges the two parameters. -/
def exchangeMap : dualNumberPairBase k ⟶ dualNumberPairBase k :=
  Over.homMk (Spec.map (CommRingCat.ofHom exchange.toRingHom)) (by
    show Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext exchange.commutes))

theorem exchangeMap_exchangeMap : exchangeMap (k := k) ≫ exchangeMap = 𝟙 _ := by
  refine Over.OverMorphism.ext ?_
  show Spec.map _ ≫ Spec.map _ = 𝟙 _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
    show exchange.toRingHom.comp exchange.toRingHom = RingHom.id (DualNumber (DualNumber k)) from
      RingHom.ext (AlgHom.congr_fun exchange_exchange)]
  exact Spec.map_id _

theorem exchangeMap_comp {x y : DualNumber (DualNumber k)} (hx : x * x = 0) (hy : y * y = 0)
    (h : exchange x = y) : exchangeMap ≫ pairToDualNumbers k x hx = pairToDualNumbers k y hy := by
  refine Over.OverMorphism.ext ?_
  show Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
    show exchange.toRingHom.comp (pairHom x hx).toRingHom = (pairHom y hy).toRingHom from
      RingHom.ext (AlgHom.congr_fun (DualNumber.algHom_ext
        (f := exchange.comp (pairHom x hx)) (g := pairHom y hy) (by simp [h])))]

/-- The bracket is antisymmetric. -/
theorem bracket_swap {σ σ' τ : t.toDeformation.infinitesimalAut}
    (h : IsInfinitesimalBracket t σ σ' τ) : IsInfinitesimalBracket t σ' σ τ⁻¹ := by
  obtain ⟨D, r, φ, φ', φ'', a, b, c, hr, hφ, hφ', hφ'', e, e', e'', ha, hea, hb, heb, hc, hec,
    h⟩ := h
  let g : dualNumberPairBase k ≅ dualNumberPairBase k :=
    ⟨exchangeMap, exchangeMap, exchangeMap_exchangeMap, exchangeMap_exchangeMap⟩
  have hg : pairToPoint k = g.hom ≫ pairToPoint k := Over.mkIdTerminal.hom_ext _ _
  let i : D ≅ D := Functor.IsStronglyCartesian.domainIsoOfBaseIso p hg r r
  have hi : i.hom ≫ r = r := Functor.IsStronglyCartesian.fac p (pairToPoint k) r hg r
  have hil : p.IsHomLift g.hom i.hom :=
    Functor.IsStronglyCartesian.domainUniqueUpToIso_inv_isHomLift p hg r r
  have := IsHomLift.inv_lift_inv p g i
  have lift {x y : DualNumber (DualNumber k)} (hx : x * x = 0) (hy : y * y = 0)
      (h : exchange x = y) {ψ : D ⟶ t.obj} (hψ : p.IsHomLift (pairToDualNumbers k x hx) ψ) :
      p.IsHomLift (pairToDualNumbers k y hy) (i.hom ≫ ψ) := by
    rw [← exchangeMap_comp hx hy h]
    exact inferInstanceAs (p.IsHomLift (g.hom ≫ _) _)
  have conj {d : Aut D} (hd : p.IsHomLift (𝟙 (dualNumberPairBase k)) d.hom) :
      p.IsHomLift (𝟙 (dualNumberPairBase k)) (i.symm.conjAut d).hom := by
    have h : p.IsHomLift (g.hom ≫ 𝟙 _ ≫ g.inv) (i.hom ≫ d.hom ≫ i.inv) := inferInstance
    rw [Category.id_comp, g.hom_inv_id] at h
    exact h
  have comm {d : Aut D} {ψ : D ⟶ t.obj} {ρ : t.obj ⟶ t.obj} (h : d.hom ≫ ψ = ψ ≫ ρ) :
      (i.symm.conjAut d).hom ≫ i.hom ≫ ψ = (i.hom ≫ ψ) ≫ ρ := by
    show (i.hom ≫ d.hom ≫ i.inv) ≫ i.hom ≫ ψ = _
    simp [h]
  refine ⟨D, r, i.hom ≫ φ', i.hom ≫ φ, i.hom ≫ φ'', i.symm.conjAut b, i.symm.conjAut a,
    i.symm.conjAut c⁻¹, hr, lift _ _ exchange_secondParameter hφ',
    lift _ _ exchange_firstParameter hφ, lift _ _ ?_ hφ'', by rw [Category.assoc, e', hi],
    by rw [Category.assoc, e, hi], by rw [Category.assoc, e'', hi], conj hb, comm heb, conj ha,
    comm hea, conj (IsHomLift.lift_id_inv p _ c), comm ?_, ?_⟩
  · rw [map_mul, exchange_firstParameter, exchange_secondParameter,
      mul_comm (G := DualNumber (DualNumber k))]
  · refine (Iso.inv_comp_eq c).2 ?_
    show φ'' = c.hom ≫ φ'' ≫ τ.1.inv
    rw [← Category.assoc, hec, Category.assoc, τ.1.hom_inv_id, Category.comp_id]
  · rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, ← h]
    exact congrArg _ (by group)

end General

section Model

open scoped Matrix

/-- In the trivial bundle of rank two the multiple of `1 + ε A` by `a` is `1 + ε a A` and nothing
else. -/
theorem smul_moving_iff (a : k) (A C : Matrix (Fin 2) (Fin 2) k) :
    IsInfinitesimalSMul (trivialFrames k) a (moving A) (moving C) ↔ C = a • A := by
  suffices h : IsInfinitesimalSMul (trivialFrames k) a (moving A) (moving (a • A)) from
    ⟨fun hC => moving_injective ((existsUnique_smul _ a (moving A)).unique hC h),
      fun hC => hC ▸ h⟩
  let f : DualNumber k →ₐ[k] DualNumber k :=
    TrivSqZeroExt.map (a • LinearMap.id (R := k) (M := k))
  let φ : (trivialFrames k).obj ⟶ (trivialFrames k).obj :=
    ⟨squareZeroMap k (a • LinearMap.id (R := k) (M := k)), 1⟩
  refine ⟨φ, IsHomLift.map (forgetFrame k) φ,
    Frame.Hom.ext (squareZeroMap_smul_comp a) (by simp only [φ, comp_mat, trivialFrames, map_one]; exact one_mul _),
    Frame.Hom.ext (by simp [moving, φ]; rfl) ?_⟩
  simp only [comp_mat, φ, moving, map_one, mul_one]
  refine (one_mul _).trans (Eq.trans ?_ (pull_toGauge f _ rfl (onePlusUnit A)).symm)
  refine congrArg toGauge (Units.ext (Matrix.ext fun i j => ?_))
  by_cases hij : i = j <;> ext <;>
    simp [onePlusUnit, onePlus, f, hij, mul_comm]

theorem globalMap_pair (x : DualNumber (DualNumber k)) (hx : x * x = 0) (z : DualNumber k) :
    (globalMap (W := squareZeroBase k k) (W' := dualNumberPairBase k) (pairToDualNumbers k x hx)
        (toSpecSections (DualNumber k) z) : globalFunctions (dualNumberPairBase k)) =
      toSpecSections (DualNumber (DualNumber k)) (pairHom x hx z) := by
  refine Eq.trans ?_ (congrArg (fun ψ => ψ.hom z) (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (R := DualNumber k) (S := DualNumber (DualNumber k))
      (pairHom x hx).toRingHom))).symm
  show ((pairToDualNumbers k x hx).left.appLE ⊤ ⊤ le_top).hom _ =
    (Spec.map (CommRingCat.ofHom (R := DualNumber k) (S := DualNumber (DualNumber k))
      (pairHom x hx).toRingHom)).appTop.hom _
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  rfl

theorem pull_moving (x : DualNumber (DualNumber k)) (hx : x * x = 0)
    (A : Matrix (Fin 2) (Fin 2) k) :
    pull (S := squareZeroBase k k) (S' := dualNumberPairBase k) (pairToDualNumbers k x hx)
        ((moving A).1.hom.mat : Gauge (squareZeroBase k k)) =
      toGauge (R := DualNumber (DualNumber k)) (atPair x hx A) :=
  Units.ext (Matrix.ext fun i j => globalMap_pair x hx (onePlus A i j))

/-- The commutator of `1 + ε A` and `1 + ε' B` is `1 + ε ε' (AB - BA)`. -/
theorem commutator_atPair (A B C : Matrix (Fin 2) (Fin 2) k) :
    atPair (firstParameter k) (firstParameter_mul_self k) A *
          atPair (secondParameter k) (secondParameter_mul_self k) B *
          (atPair (firstParameter k) (firstParameter_mul_self k) A)⁻¹ *
          (atPair (secondParameter k) (secondParameter_mul_self k) B)⁻¹ =
        atPair (firstParameter k * secondParameter k) (parameters_mul_self k) C ↔
      C = A * B - B * A := by
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, Units.ext_iff, Units.val_mul, Units.val_mul,
    Units.val_mul, coe_atPair, coe_atPair, coe_atPair]
  let ι : Matrix (Fin 2) (Fin 2) k →+* Matrix (Fin 2) (Fin 2) (DualNumber (DualNumber k)) :=
    (algebraMap k (DualNumber (DualNumber k))).mapMatrix
  have hι : ∀ M : Matrix (Fin 2) (Fin 2) k, M.map (algebraMap k (DualNumber (DualNumber k))) = ι M :=
    fun M => rfl
  have hx := firstParameter_mul_self k
  have hy := secondParameter_mul_self k
  generalize hxd : firstParameter k = x at hx ⊢
  generalize hyd : secondParameter k = y at hy ⊢
  have h2 : ∀ (a b : DualNumber (DualNumber k))
      (M N : Matrix (Fin 2) (Fin 2) (DualNumber (DualNumber k))),
      (a • M) * (b • N) = (a * b) • (M * N) := fun a b M N => Matrix.ext fun i j => by
        simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
  have expand : (1 + x • ι A) * (1 + y • ι B) =
      1 + x • ι A + y • ι B + (x * y) • ι (A * B) := by
    simp only [add_mul, mul_add, one_mul, mul_one, h2, map_mul]
    abel
  have hyy : x * y * y = 0 := by rw [mul_assoc, hy, mul_zero]
  have hxx : x * y * x = 0 := by rw [mul_comm x y, mul_assoc, hx, mul_zero]
  have expand' : (1 + (x * y) • ι C) * (1 + y • ι B) * (1 + x • ι A) =
      1 + x • ι A + y • ι B + (x * y) • ι (B * A + C) := by
    simp only [add_mul, mul_add, one_mul, mul_one, h2, hyy, hxx, zero_smul, add_zero, map_mul,
      map_add, smul_add, mul_comm y x]
    abel
  simp only [hι]
  rw [expand, expand', add_right_inj, eq_comm]
  constructor
  · intro h
    rw [eq_sub_iff_add_eq, add_comm]
    refine Matrix.ext fun i j => ?_
    have h' := congrArg (fun M : Matrix (Fin 2) (Fin 2) (DualNumber (DualNumber k)) =>
      TrivSqZeroExt.snd (TrivSqZeroExt.snd (M i j))) h
    simp only [ι, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply] at h'
    simpa [← hxd, ← hyd, firstParameter, secondParameter, algebraMap_pair] using h'
  · rintro rfl
    rw [add_sub_cancel]

/-- The bracket relation in the category of trivial bundles is the commutator of the matrices
pulled back to the pairs of dual numbers. -/
theorem bracket_iff (σ σ' τ : (trivialFrames k).toDeformation.infinitesimalAut) :
    IsInfinitesimalBracket (trivialFrames k) σ σ' τ ↔
      pull (pairToDualNumbers k (firstParameter k) (firstParameter_mul_self k))
            (σ.1.hom.mat : Gauge (squareZeroBase k k)) *
          pull (pairToDualNumbers k (secondParameter k) (secondParameter_mul_self k))
            (σ'.1.hom.mat : Gauge (squareZeroBase k k)) *
          (pull (pairToDualNumbers k (firstParameter k) (firstParameter_mul_self k))
            (σ.1.hom.mat : Gauge (squareZeroBase k k)))⁻¹ *
          (pull (pairToDualNumbers k (secondParameter k) (secondParameter_mul_self k))
            (σ'.1.hom.mat : Gauge (squareZeroBase k k)))⁻¹ =
        pull (pairToDualNumbers k (firstParameter k * secondParameter k) (parameters_mul_self k))
          (τ.1.hom.mat : Gauge (squareZeroBase k k)) := by
  constructor
  · rintro ⟨D, r, φ, φ', φ'', a, b, c, hr, hφ, hφ', hφ'', e₁, e₂, e₃, ha, hea, hb, heb, hc,
      hec, he⟩
    exact commutator_of_lifts σ σ' τ hr hφ hφ' hφ'' e₁ e₂ e₃ ha hea hb heb hc hec he
  · intro h
    have hmk : ∀ g g' : Gauge (dualNumberPairBase k),
        gaugeAut g * gaugeAut g' = gaugeAut (g * g') := fun g g' =>
      Iso.ext (Frame.Hom.ext (Category.id_comp _) (congrArg (· * g') (pull_id g)))
    have hinv : ∀ g : Gauge (dualNumberPairBase k), (gaugeAut g)⁻¹ = gaugeAut g⁻¹ := fun g =>
      Iso.ext rfl
    let D₀ : Frame k := ⟨dualNumberPairBase k⟩
    let φ (π : D₀.base ⟶ squareZeroBase k k) : D₀ ⟶ (trivialFrames k).obj := ⟨π, 1⟩
    let r : D₀ ⟶ (⟨pointBase k⟩ : Frame k) := ⟨pairToPoint k, 1⟩
    have hr : ∀ π, φ π ≫ (trivialFrames k).retraction = r := fun π =>
      Frame.Hom.ext (Over.mkIdTerminal.hom_ext _ _) (by simp [φ, r, trivialFrames])
    have hl : ∀ g : Gauge (dualNumberPairBase k),
        (forgetFrame k).IsHomLift (𝟙 (dualNumberPairBase k)) (gaugeAut g).hom := fun g =>
      IsHomLift.map (forgetFrame k) (gaugeAut g).hom
    have hc : ∀ (π : D₀.base ⟶ squareZeroBase k k)
        (σ : (trivialFrames k).toDeformation.infinitesimalAut),
        (gaugeAut (pull π (σ.1.hom.mat : Gauge (squareZeroBase k k)))).hom ≫ φ π =
          φ π ≫ σ.1.hom := fun π σ =>
      Frame.Hom.ext (by
          show 𝟙 _ ≫ π = π ≫ σ.1.hom.base
          rw [base_eq σ.2.1, Category.id_comp]; exact (Category.comp_id _).symm)
        (by
          show pull (𝟙 D₀.base) (1 : Gauge D₀.base) *
              pull π (σ.1.hom.mat : Gauge (squareZeroBase k k)) =
            pull π (σ.1.hom.mat : Gauge (squareZeroBase k k)) * (1 : Gauge D₀.base)
          rw [map_one, one_mul, mul_one])
    refine ⟨D₀, r, φ (pairToDualNumbers k (firstParameter k) (firstParameter_mul_self k)),
      φ (pairToDualNumbers k (secondParameter k) (secondParameter_mul_self k)),
      φ (pairToDualNumbers k (firstParameter k * secondParameter k) (parameters_mul_self k)), _, _, _, isStronglyCartesian r,
      IsHomLift.map (forgetFrame k) (φ _), IsHomLift.map (forgetFrame k) (φ _),
      IsHomLift.map (forgetFrame k) (φ _), hr _, hr _, hr _, hl _, hc _ σ, hl _, hc _ σ',
      hl _, hc _ τ, ?_⟩
    rw [hinv, hinv, hmk, hmk, hmk]
    exact congrArg gaugeAut h

/-- In the trivial bundle of rank two the bracket of `1 + ε A` and `1 + ε B` is
`1 + ε (AB - BA)` and nothing else. -/
theorem bracket_moving_iff (A B C : Matrix (Fin 2) (Fin 2) k) :
    IsInfinitesimalBracket (trivialFrames k) (moving A) (moving B) (moving C) ↔
      C = A * B - B * A := by
  rw [bracket_iff, pull_moving, pull_moving, pull_moving, ← commutator_atPair, ← map_inv,
    ← map_inv, ← map_mul, ← map_mul, ← map_mul]
  exact toGauge_injective.eq_iff

/-- The bracket of the two elementary nilpotent matrices is `1 + ε diag(1, -1)`, not zero. -/
theorem bracket_nilpotent :
    IsInfinitesimalBracket (trivialFrames k) (moving !![0, 1; 0, 0]) (moving !![0, 0; 1, 0])
        (moving !![1, 0; 0, -1]) ∧
      ¬ IsInfinitesimalBracket (trivialFrames k) (moving !![0, 1; 0, 0]) (moving !![0, 0; 1, 0])
        (moving 0) := by
  refine ⟨(bracket_moving_iff _ _ _).2 (by ext i j; fin_cases i <;> fin_cases j <;> simp), ?_⟩
  intro h
  simpa using congrFun (congrFun ((bracket_moving_iff _ _ _).1 h) 0) 0

end Model

end StatementNotions.InfinitesimalLieSanity

end
