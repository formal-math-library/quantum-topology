import Canon.Lemmas.FurtherNotions.AInfinityTensorProduct.Intervals
import Canon.Lemmas.FurtherNotions.AInfinityTensorProduct.ModuleMaps
import Canon.Lemmas.FurtherNotions.AInfinityTensorProduct.Values
import Canon.Lemmas.FurtherNotions.LocalHomotopyColimit.Complex
import Canon.Lemmas.StatementNotions.AInfinityTensorProduct.Arrow
import Canon.Lemmas.StatementNotions.AInfinityTensorProduct.Isomorphisms
import Canon.Lemmas.StatementNotions.AInfinityTensorProduct.OneCut
import Canon.StatementNotions.AInfinityTensorProduct

/-!
# Tests for the tensor product over an A∞ `1`-category

* One cut `t` goes to the sum of `M x [0, t] ⊗ N x [t, 1]` over all labels `x`; two cuts `s < t` go
  to the sum of `M x [0, s] ⊗ hom x y [s, t] ⊗ N y [t, 1]` over all pairs of labels, and forgetting
  one of them is the action on `M` or `N`.
* The complexes `M x [0, t] ⊗ N x [t, 1]` map to the tensor product such that a piece between two
  cuts may be glued to either side up to homotopy; maps for which this holds strictly extend.
* Maps from the tensor product to a module in degree zero are the families of maps on the complexes
  `M x [0, t] ⊗ N x [t, 1]` for which a piece between two cuts may be glued to either side.
* The local homotopy colimit of the diagram on the decompositions is quasi-isomorphic to the tensor
  product; its blob diagrams split at some cut.
* The tensor product can be formed with every interval in place of the unit interval; it depends
  functorially on the interval, and maps of modules act on it.
* Over the category with one object and the ground ring as endomorphisms, the tensor product of two
  complexes is their usual tensor product up to quasi-isomorphism.
* Over the linear category with two objects and one arrow between them, the simple modules at the
  two objects have a tensor product with homology in degree one, as their derived tensor product.
-/

noncomputable section

namespace PLBlob.AInfinityTensorProductSanity

open CategoryTheory Limits MonoidalCategory Set
open PLBlob.CutDiagram PLBlob.ArrowCategory FieldTheoryResults.BlobGluing FurtherProofs.BlobGluing
open FurtherNotions FurtherNotions.AInfinityTensorProduct FurtherNotions.LocalHocolim

universe w v u

section Values

variable {K : Type w} [CommRing K] {Obj : Type}
  {hom : Obj → Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ} {A : AInfinityCategory hom}
  {right left : Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ} (M : A.RightModule right)
  (N : A.LeftModule left)

/-- The value at one cut. -/
theorem nonempty_iso_one (t : Ioo (0 : ℝ) 1) :
    Nonempty ((AInfinityCategory.decompositionDiagram M N).obj
        (.toDual ⟨{t}, Finset.singleton_nonempty t⟩) ≅
      ∐ fun x => (right x).obj (.mk t.2.1) ⊗ (left x).obj (.mk t.2.2)) :=
  nonempty_iso_singleton t

/-- The value at two cuts, and the maps that forget one of them. -/
theorem exists_iso_two {s t : Ioo (0 : ℝ) 1} (h : s < t) :
    ∃ (i : (AInfinityCategory.decompositionDiagram M N).obj
          (.toDual ⟨{s, t}, Finset.insert_nonempty s {t}⟩) ≅
        ∐ fun x : Obj × Obj => (right x.1).obj (.mk s.2.1) ⊗
          (hom x.1 x.2).obj (.mk (Subtype.coe_lt_coe.2 h)) ⊗ (left x.2).obj (.mk t.2.2))
      (i₁ : (AInfinityCategory.decompositionDiagram M N).obj
          (.toDual ⟨{s}, Finset.singleton_nonempty s⟩) ≅
        ∐ fun x => (right x).obj (.mk s.2.1) ⊗ (left x).obj (.mk s.2.2))
      (i₂ : (AInfinityCategory.decompositionDiagram M N).obj
          (.toDual ⟨{t}, Finset.singleton_nonempty t⟩) ≅
        ∐ fun x => (right x).obj (.mk t.2.1) ⊗ (left x).obj (.mk t.2.2)), ∀ x : Obj × Obj,
      Sigma.ι _ x ≫ i.inv ≫ (AInfinityCategory.decompositionDiagram M N).map
          (homOfLE (OrderDual.toDual_le_toDual.2 (by simp))) ≫ i₁.hom =
        _ ◁ N.act x.1 x.2 h t.2.2 ≫
          Sigma.ι (fun x => (right x).obj (.mk s.2.1) ⊗ (left x).obj (.mk s.2.2)) x.1 ∧
      Sigma.ι _ x ≫ i.inv ≫ (AInfinityCategory.decompositionDiagram M N).map
          (homOfLE (OrderDual.toDual_le_toDual.2 (by simp))) ≫ i₂.hom =
        (α_ _ _ _).inv ≫ M.act x.1 x.2 s.2.1 h ▷ _ ≫
          Sigma.ι (fun x => (right x).obj (.mk t.2.1) ⊗ (left x).obj (.mk t.2.2)) x.2 :=
  exists_iso_forget _ _ _ h

/-- A piece between two cuts may be glued to either side. -/
theorem exists_balanced : ∃ i : ∀ u : Ioo (0 : ℝ) 1 × Obj,
    (right u.2).obj (.mk u.1.2.1) ⊗ (left u.2).obj (.mk u.1.2.2) ⟶
      AInfinityCategory.tensorProduct M N,
    (∀ (u v : Ioo (0 : ℝ) 1 × Obj) (h : u.1 < v.1), Nonempty (Homotopy
      (M.act u.2 v.2 u.1.2.1 h ▷ _ ≫ i v) ((α_ _ _ _).hom ≫ _ ◁ N.act u.2 v.2 h v.1.2.2 ≫ i u))) ∧
    ∀ (T : ChainComplex (ModuleCat.{w} K) ℕ) (f : ∀ u : Ioo (0 : ℝ) 1 × Obj,
        (right u.2).obj (.mk u.1.2.1) ⊗ (left u.2).obj (.mk u.1.2.2) ⟶ T),
      (∀ (u v : Ioo (0 : ℝ) 1 × Obj) (h : u.1 < v.1), M.act u.2 v.2 u.1.2.1 h ▷ _ ≫ f v =
        (α_ _ _ _).hom ≫ _ ◁ N.act u.2 v.2 h v.1.2.2 ≫ f u) →
      ∃ g : AInfinityCategory.tensorProduct M N ⟶ T, ∀ u, i u ≫ g = f u :=
  ⟨AInfinityCategory.cut M N, fun _ _ h => AInfinityCategory.nonempty_homotopy_cut M N h,
    fun _ f hf => ⟨_, AInfinityCategory.cut_desc M N f hf⟩⟩

/-- In degree zero the tensor product is the quotient by the two ways to glue a piece. -/
theorem existsUnique_desc {T : ChainComplex (ModuleCat.{w} K) ℕ} (hT : ∀ n, n ≠ 0 → IsZero (T.X n))
    (f : ∀ u : Ioo (0 : ℝ) 1 × Obj,
      (right u.2).obj (.mk u.1.2.1) ⊗ (left u.2).obj (.mk u.1.2.2) ⟶ T)
    (hf : ∀ (u v : Ioo (0 : ℝ) 1 × Obj) (h : u.1 < v.1), M.act u.2 v.2 u.1.2.1 h ▷ _ ≫ f v =
      (α_ _ _ _).hom ≫ _ ◁ N.act u.2 v.2 h v.1.2.2 ≫ f u) :
    ∃! g : AInfinityCategory.tensorProduct M N ⟶ T, ∀ u, AInfinityCategory.cut M N u ≫ g = f u :=
  ⟨_, AInfinityCategory.cut_desc M N f hf, fun _ h => AInfinityCategory.hom_ext_of_isZero M N hT
    fun u => (h u).trans (AInfinityCategory.cut_desc M N f hf u).symm⟩

/-- The local homotopy colimit gives the same tensor product. -/
theorem exists_quasiIso_localHocolim : ∃ (Z : ChainComplex (ModuleCat.{w} K) ℕ)
    (f : Z ⟶ AInfinityCategory.tensorProduct M N)
    (g : Z ⟶ localHocolim (AInfinityCategory.decompositionDiagram M N)), QuasiIso f ∧ QuasiIso g :=
  LocalHocolim.exists_quasiIso _

/-- The blob diagrams of the local homotopy colimit split. -/
theorem exists_splitting {x : Finset (Ioo (0 : ℝ) 1)} (hx : x.Nonempty)
    {E : Finset (Blob (Ioo (0 : ℝ) 1))} (h : IsBlobDiagram x E) :
    ∃ t ∈ x, ∀ B ∈ E, B.upper ≤ t ∨ t ≤ B.lower :=
  h.exists_splitting hx

/-- The tensor product depends functorially on the interval. -/
theorem exists_functor : ∃ (T : OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ)
    (i : ∀ x, GluingMap (right x) (left x) T)
    (e : T.obj .unit ≅ AInfinityCategory.tensorProduct M N),
    (∀ x, (i x).IsNatural) ∧ ∀ u : Ioo (0 : ℝ) 1 × Obj,
      i u.2 u.1.2.1 u.1.2.2 ≫ e.hom = AInfinityCategory.cut M N u :=
  ⟨onIntervals M N, sides M N, Iso.refl _, sides_natural M N, fun _ => Category.comp_id _⟩

/-- Maps of right modules act on the tensor product. -/
theorem tensor_rightModuleMap {right' right'' : Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ}
    {M' : A.RightModule right'} {M'' : A.RightModule right''} (g : RightModuleMap M M')
    (g' : RightModuleMap M' M'') :
    (RightModuleMap.id M).tensor N = 𝟙 _ ∧ (g.comp g').tensor N = g.tensor N ≫ g'.tensor N ∧
      ∀ u, AInfinityCategory.cut M N u ≫ g.tensor N =
        (g.app u.2).app _ ▷ _ ≫ AInfinityCategory.cut M' N u :=
  ⟨RightModuleMap.tensor_id N, RightModuleMap.tensor_comp g g' N, g.cut_tensor N⟩

end Values

/-- The tensor product of complexes over the ground ring. -/
theorem exists_quasiIso {K : Type w} [CommRing K] (X Y : ChainComplex (ModuleCat.{w} K) ℕ) :
    ∃ (A : AInfinityCategory fun _ _ : Unit =>
        (Functor.const OneBall).obj (𝟙_ (ChainComplex (ModuleCat.{w} K) ℕ)))
      (M : A.RightModule fun _ => (Functor.const OneBall).obj X)
      (N : A.LeftModule fun _ => (Functor.const OneBall).obj Y)
      (f : AInfinityCategory.tensorProduct M N ⟶ X ⊗ Y), QuasiIso f := by
  obtain ⟨A, hA, hA'⟩ := AInfinityCategory.exists_const (K := K) (Obj := Unit)
    (hom := fun _ _ => 𝟙_ _) (comp := fun _ _ _ => (λ_ _).hom) (one := fun _ => 𝟙 _)
    (fun _ _ _ _ => by monoidal) (fun _ _ => by simp) fun _ _ => by simp [unitors_equal]
  obtain ⟨M, hM⟩ := AInfinityCategory.exists_rightModule_const hA hA' (P := fun _ => X)
    (fun _ _ => (ρ_ _).hom) (fun _ _ _ => by monoidal) fun _ => by simp
  obtain ⟨N, hN⟩ := AInfinityCategory.exists_leftModule_const hA hA' (P := fun _ => Y)
    (fun _ _ => (λ_ _).hom) (fun _ _ _ => by monoidal) fun _ => by simp
  have : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  refine ⟨A, M, N, hocolimDesc (cutCocone (T := X ⊗ Y) _ _ _ (fun _ => 𝟙 _) _ _ _ fun u v h => ?_),
    quasiIso_cutCocone _ _ _ _ (fun u v h => ?_) fun _ => inferInstance⟩
  · rw [hM, hN]
    simp
  · rw [hN]
    infer_instance

theorem diagram_congr {C Obj : Type} [LinearOrder C] {V : Type u} [Category.{v} V]
    [MonoidalCategory V] {H : ∀ u v : C × Obj, u.1 < v.1 → V} {E S : C × Obj → V}
    [∀ x : Finset C, HasCoproductsOfShape (x → Obj) V]
    {c c' : ∀ (u v w : C × Obj) (h : u.1 < v.1) (h' : v.1 < w.1),
      H u v h ⊗ H v w h' ⟶ H u w (h.trans h')}
    {e e' : ∀ (u v : C × Obj) (h : u.1 < v.1), H u v h ⊗ E v ⟶ E u}
    {s s' : ∀ (u v : C × Obj) (h : u.1 < v.1), S u ⊗ H u v h ⟶ S v}
    (h₁ : c = c') (h₂ : e = e') (h₃ : s = s') (hc he hs) :
    diagram c e s hc he hs = diagram c' e' s' (h₁ ▸ hc) (by subst h₁ h₂; exact he)
      (by subst h₁ h₃; exact hs) := by
  subst h₁ h₂ h₃
  rfl

/-- The tensor product of the simple modules at the two ends of an arrow. -/
theorem exists_not_exactAt (K : Type w) [CommRing K] [Nontrivial K] :
    ∃ (A : AInfinityCategory fun x y : Bool =>
        (Functor.const OneBall).obj (ind (ChainComplex (ModuleCat.{w} K) ℕ) (x ≤ y)))
      (M : A.RightModule fun x => (Functor.const OneBall).obj (ind _ (x = false)))
      (N : A.LeftModule fun x => (Functor.const OneBall).obj (ind _ (x = true))),
      ¬(AInfinityCategory.tensorProduct M N).ExactAt 1 := by
  obtain ⟨A, M, N, hA, hM, hN⟩ := exists_modules K
  refine ⟨A, M, N, ?_⟩
  rw [AInfinityCategory.tensorProduct, AInfinityCategory.decompositionDiagram,
    diagram_congr (c' := comp K (Ioo (0 : ℝ) 1)) (e' := leftAct K (Ioo (0 : ℝ) 1))
      (s' := rightAct K (Ioo (0 : ℝ) 1)) (by rw [hA]; rfl) (by rw [hN]; rfl) (by rw [hM]; rfl)]
  exact not_exactAt_hocolim (s := ⟨1 / 3, by norm_num, by norm_num⟩)
    (t := ⟨2 / 3, by norm_num, by norm_num⟩) (by norm_num) _ _ _

end PLBlob.AInfinityTensorProductSanity

end
