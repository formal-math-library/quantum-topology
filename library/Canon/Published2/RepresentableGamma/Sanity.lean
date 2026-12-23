/-
Tests for the representable Γ-spaces and their spectra.
-/
import Canon.Lemmas.Links2.RepresentableGamma.Adjunction
import Canon.Published2.RepresentableGamma

/-!
# Tests for the representable Γ-spaces and their spectra

* The elements of `Γ^r` at `⟨m⟩` are the `r`-tuples of elements of `⟨m⟩`, and maps act on the
  entries. Maps from `Γ^r` to a Γ-space `A` are the vertices of `A` at `⟨r⟩`.
* The spectrum of `Γ^r` is the `r`-fold power of the spectrum of `Γ^1`, whose `n`-th level is the
  `n`-sphere; its first level has `(k + 1) ^ r` simplices in degree `k`.
* The Γ-space of an Ω-spectrum `K` is a point at `⟨0⟩`.  The maps to it from a Γ-space `A` are the
  coherent maps from the spectrum of `A` to `K`, naturally in `A`.
-/

namespace Published2.RepresentableGammaSanity

open CategoryTheory HigherCat Opposite RepresentableGamma Simplicial

universe u

/-- The tuple of the values of a pointed map out of `⟨r⟩`. -/
def tuple {r m : ℕ} {k : SimplexCategoryᵒᵖ}
    (x : ((gammaSpace.{u}.obj (op (r : SegalGamma))).obj (m : SegalGamma)).obj k) :
    Fin r → Fin (m + 1) := fun i => x.down.hom.toFun i.succ

/-- Value: the elements of `Γ^r` at `⟨m⟩` are the `r`-tuples of elements of `⟨m⟩`. -/
theorem tuple_bijective (r m : ℕ) (k : SimplexCategoryᵒᵖ) :
    Function.Bijective (tuple.{u} (r := r) (m := m) (k := k)) := by
  constructor
  · intro x y h
    refine ULift.ext _ _ (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun i => ?_)))
    refine Fin.cases ?_ (fun i => congrFun h i) i
    exact x.down.hom.map_point.trans y.down.hom.map_point.symm
  · intro t
    exact ⟨⟨InducedCategory.homMk ⟨Fin.cons 0 t, rfl⟩⟩, funext fun i => rfl⟩

/-- Property: a map of pointed sets acts on each entry of a tuple. -/
theorem tuple_map {r m m' : ℕ} {k : SimplexCategoryᵒᵖ}
    (f : @Quiver.Hom SegalGamma _ m m')
    (x : ((gammaSpace.{u}.obj (op (r : SegalGamma))).obj (m : SegalGamma)).obj k) :
    tuple (((gammaSpace.obj (op (r : SegalGamma))).map f).app k x) = f.hom.toFun ∘ tuple x :=
  rfl

/-- Property: the faces and degeneracies do not change a tuple. -/
theorem tuple_face {r m : ℕ} {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l)
    (x : ((gammaSpace.{u}.obj (op (r : SegalGamma))).obj (m : SegalGamma)).obj k) :
    tuple (((gammaSpace.obj (op (r : SegalGamma))).obj m).map θ x) = tuple x :=
  rfl

/-- Value: at `⟨m⟩` the Γ-space `Γ^r` has `(m + 1) ^ r` simplices in each degree. -/
theorem card_gammaSpace (r m k : ℕ) :
    Nat.card (((gammaSpace.{u}.obj (op (r : SegalGamma))).obj (m : SegalGamma)) _⦋k⦌) =
      (m + 1) ^ r :=
  (Nat.card_congr (Equiv.ofBijective _ (tuple_bijective r m (op ⦋k⦌)))).trans (by simp)

/-- Property: a pointed map `⟨r⟩ → ⟨s⟩` gives the map `Γ^s → Γ^r` that composes with it. -/
theorem gammaSpace_map {r s : SegalGamma} (f : r ⟶ s) (m : SegalGamma) (k : SimplexCategoryᵒᵖ)
    (x : s ⟶ m) : ((gammaSpace.{u}.map f.op).app m).app k ⟨x⟩ = ⟨f ≫ x⟩ :=
  rfl

/-- Property, the Yoneda lemma: a map from `Γ^r` to a Γ-space `A` is given by a vertex of `A` at
`⟨r⟩`, the image of the identity. -/
theorem eval_bijective (A : SegalGamma ⥤ SSet.{u}) (r : SegalGamma) :
    Function.Bijective fun φ : gammaSpace.obj (op r) ⟶ A => (φ.app r).app (op ⦋0⦌) ⟨𝟙 r⟩ := by
  have key : ∀ (φ : gammaSpace.obj (op r) ⟶ A) (m : SegalGamma) (k : SimplexCategoryᵒᵖ) (f : r ⟶ m),
      (φ.app m).app k ⟨f⟩ = (A.obj m).map (SimplexCategory.const k.unop ⦋0⦌ 0).op
        ((A.map f).app (op ⦋0⦌) ((φ.app r).app (op ⦋0⦌) ⟨𝟙 r⟩)) := fun φ m k f => by
    have h1 := ConcreteCategory.congr_hom (congrArg (fun t => t.app (op ⦋0⦌)) (φ.naturality f)) ⟨𝟙 r⟩
    have h2 := NatTrans.naturality_apply (φ.app m) (SimplexCategory.const k.unop ⦋0⦌ 0).op ⟨𝟙 r ≫ f⟩
    exact (congrArg (fun g => (φ.app m).app k ⟨g⟩) (Category.id_comp f).symm).trans
      (h2.trans (congrArg _ h1))
  constructor
  · intro φ ψ h
    ext m k ⟨f⟩
    exact (key φ m k f).trans ((congrArg (fun a => (A.obj m).map
      (SimplexCategory.const k.unop ⦋0⦌ 0).op ((A.map f).app (op ⦋0⦌) a)) h).trans (key ψ m k f).symm)
  · intro a
    refine ⟨{ app := fun m =>
      { app := fun k => ↾fun f => (A.obj m).map (SimplexCategory.const k.unop ⦋0⦌ 0).op
          ((A.map f.down).app (op ⦋0⦌) a)
        naturality := fun k l θ => ?_ }, naturality := fun m m' f => ?_ }, ?_⟩
    · ext f
      exact ConcreteCategory.congr_hom ((A.obj m).map_comp
        (SimplexCategory.const k.unop ⦋0⦌ 0).op θ) ((A.map f.down).app (op ⦋0⦌) a)
    · ext k g
      change (A.obj m').map _ ((A.map (g.down ≫ f)).app (op ⦋0⦌) a) =
        (A.map f).app k ((A.obj m).map _ ((A.map g.down).app (op ⦋0⦌) a))
      rw [A.map_comp, NatTrans.naturality_apply]
      rfl
    · change (A.obj r).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op ((A.map (𝟙 r)).app (op ⦋0⦌) a) = a
      rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌), A.map_id, op_id,
        (A.obj r).map_id]
      rfl

/-! ### The spectrum of `Γ^r` -/

open CobordismProgram

/-- The simplex of the spectrum of `Γ^r` given by a pointed map from `⟨r⟩` to the simplices of the
sphere. -/
def simplex {r n : ℕ} {k : SimplexCategoryᵒᵖ}
    (x : ((gammaSpace.{u}.obj (op (r : SegalGamma))).obj ((sphereIndex n).obj k)).obj k) :
    ((spectrum.{u}.obj (op (r : SegalGamma))).X n).obj k :=
  Quot.mk _ (some x)

/-- Value: in each degree the `n`-th level of the spectrum of `Γ^r` consists of the `r`-tuples of
simplices of the `n`-sphere. -/
theorem simplex_bijective (r n : ℕ) (k : SimplexCategoryᵒᵖ) :
    Function.Bijective (simplex.{u} (r := r) (n := n) (k := k)) := by
  have hz : ∀ x : ((gammaSpace.{u}.obj (op (r : SegalGamma))).obj ((0 : ℕ) : SegalGamma)).obj k,
      ((gammaSpace.obj (op (r : SegalGamma))).map (fromZero ((sphereIndex n).obj k))).app k x =
        ⟨InducedCategory.homMk ⟨fun _ => 0, rfl⟩⟩ := fun x =>
    (tuple_bijective r _ k).1 (funext fun i =>
      (congrArg (fromZero ((sphereIndex n).obj k)).hom.toFun
        (Fin.fin_one_eq_zero (tuple (m := 0) x i))).trans
        (fromZero ((sphereIndex n).obj k)).hom.map_point)
  constructor
  · refine Function.LeftInverse.injective (g := Quot.lift (fun o => o.getD
      ⟨InducedCategory.homMk ⟨fun _ => 0, rfl⟩⟩) ?_) fun x => rfl
    rintro _ _ ⟨rfl, x, rfl⟩
    exact hz x
  · rintro ⟨_ | x⟩
    · exact ⟨⟨InducedCategory.homMk ⟨fun _ => 0, rfl⟩⟩,
        Quot.sound ⟨rfl, ⟨InducedCategory.homMk ⟨fun _ => 0, rfl⟩⟩, congrArg some (hz _).symm⟩⟩
    · exact ⟨x, rfl⟩

/-- Value: the first level of the spectrum of `Γ^r` has `(k + 1) ^ r` simplices in degree `k`, as
the circle has `k + 1`. -/
theorem card_level_one (r k : ℕ) :
    Nat.card (((spectrum.{u}.obj (op (r : SegalGamma))).X 1) _⦋k⦌) = (k + 1) ^ r := by
  refine (Nat.card_congr (Equiv.ofBijective _ (simplex_bijective r 1 (op ⦋k⦌)))).symm.trans
    ((Nat.card_congr (Equiv.ofBijective _ (tuple_bijective r (1 * k) (op ⦋k⦌)))).trans ?_)
  simp

/-- The pointed map from `⟨1⟩` to `⟨r⟩` with value the `i`-th element. -/
def point {r : ℕ} (i : Fin r) : @Quiver.Hom SegalGamma _ (1 : ℕ) r :=
  InducedCategory.homMk ⟨Fin.cons 0 fun _ => i.succ, rfl⟩

/-- Property: the spectrum of `Γ^r` is the `r`-fold power of the spectrum of `Γ^1`: the elements of
`⟨r⟩` give the projections. -/
theorem projections_bijective (r n : ℕ) (k : SimplexCategoryᵒᵖ) :
    Function.Bijective fun (x : ((spectrum.{u}.obj (op (r : SegalGamma))).X n).obj k) (i : Fin r) =>
      ((spectrum.map (point i).op).app n).app k x := by
  have h1 := simplex_bijective.{u} r n k
  have h2 := simplex_bijective.{u} 1 n k
  have h3 : ∀ (x : ((gammaSpace.{u}.obj (op (r : SegalGamma))).obj ((sphereIndex n).obj k)).obj k)
      (i : Fin r), ((spectrum.map (point i).op).app n).app k (simplex x) =
        simplex (((gammaSpace.map (point i).op).app ((sphereIndex n).obj k)).app k x) :=
    fun _ _ => rfl
  constructor
  · intro x y h
    obtain ⟨x, rfl⟩ := h1.2 x
    obtain ⟨y, rfl⟩ := h1.2 y
    refine congrArg simplex ((tuple_bijective r _ k).1 (funext fun i => ?_))
    exact congrFun (congrArg tuple (h2.1 (congrFun h i))) 0
  · intro t
    choose s hs using fun i => h2.2 (t i)
    obtain ⟨x, hx⟩ := (tuple_bijective.{u} r ((sphereIndex n).obj k) k).2 fun i => tuple (s i) 0
    refine ⟨simplex x, funext fun i => (congrArg simplex ((tuple_bijective 1 _ k).1
      (funext fun j => ?_))).trans (hs i)⟩
    obtain rfl := Fin.fin_one_eq_zero j
    exact congrFun hx i

/-! ### The Γ-space of an Ω-spectrum -/

/-- Value: at `⟨0⟩` the Γ-space of an Ω-spectrum is a point. -/
theorem card_mapping_zero (K : SSet.Spectrum.OmegaSpectrum.{u}) (k : ℕ) :
    Nat.card (((mapping.obj K).obj ((0 : ℕ) : SegalGamma)) _⦋k⦌) = 1 := by
  have hb : ∀ (n : ℕ) (l : SimplexCategoryᵒᵖ)
      (x : ((spectrum.{u}.obj (op ((0 : ℕ) : SegalGamma))).X n).obj l),
      x = CoherentSpectrumMap.baseAt (spectrum.obj (op ((0 : ℕ) : SegalGamma))) n l := fun n l x => by
    obtain ⟨_ | f⟩ := x
    · rfl
    · exact (congrArg (fun g => Quot.mk _ (some g))
        (ULift.ext f ⟨fromZero _⟩ (eq_fromZero f.down))).trans (mk_fromZero n l)
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun c c' => CoherentSpectrumMap.ext_apply (fun n l x κ => ?_) fun n l x κ e h => ?_⟩,
    ⟨((mapping.obj K).obj ((0 : ℕ) : SegalGamma)).map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op
      (coherentMapsSpace.zero _ K.obj)⟩⟩
  · rw [hb n l x]
    exact (CoherentSpectrumMap.app_base_apply _ n l κ).trans
      (CoherentSpectrumMap.app_base_apply _ n l κ).symm
  · rw [hb n l x]
    exact (CoherentSpectrumMap.homotopy_base_apply _ n l κ e h).trans
      (CoherentSpectrumMap.homotopy_base_apply _ n l κ e h).symm

/-- Property: the equivalence between the maps from a Γ-space to the Γ-space of an Ω-spectrum `K`
and the coherent maps from its spectrum to `K` is natural in the Γ-space. -/
theorem homEquiv_naturality {A B : SegalGamma ⥤ SSet.{u}} {K : SSet.Spectrum.OmegaSpectrum.{u}}
    (g : A ⟶ B) (φ : B ⟶ mapping.obj K) :
    homEquiv (g ≫ φ) = CoherentSpectrumMap.source (deloopingSpectrumSSet.map g) (homEquiv φ) := by
  refine CoherentSpectrumMap.ext_apply (fun n l x _ => ?_) fun n l x _ e h => ?_
  · obtain ⟨_ | a⟩ := x <;> rfl
  · obtain ⟨_ | a⟩ := x <;> rfl

end Published2.RepresentableGammaSanity
