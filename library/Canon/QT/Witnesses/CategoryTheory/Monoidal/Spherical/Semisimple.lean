import Canon.CategoryTheory.Monoidal.Spherical.Semisimple
import Canon.CategoryTheory.Monoidal.Spherical.Semisimple.Sanity

namespace QT.Witnesses.CategoryTheory.Monoidal.Spherical.Semisimple

open _root_.CategoryTheory _root_.CategoryTheory.SemisimpleSphericalSanity

theorem isSemisimpleSpherical_vecZ2Sgn :
    PivotalCategory.IsSemisimpleSpherical (Tw ℚ ℤˣ sgn) ℚ :=
  isSphericalFusion_sgn.toIsSemisimpleSpherical

end QT.Witnesses.CategoryTheory.Monoidal.Spherical.Semisimple
