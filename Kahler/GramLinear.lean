module

public import Kahler.MetricHessian
public import Kahler.ScalarHessian

/-! # Linearity of the matrix of mixed second derivatives -/
@[expose] public section
namespace Kahler.ComplexHessian
variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (U V : ι → E) {x : E} {f g : E → ℂ}

theorem gram_linear (s t : ℂ) (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    gram U V (fun z => s * f z + t * g z) x = s • gram U V f x + t • gram U V g x :=
  Matrix.ext fun i j => ScalarHessian.metric_linear U V s t hf hg i j

theorem gram_sub (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    gram U V (f - g) x = gram U V f x - gram U V g x := by
  simpa only [one_mul, neg_one_mul, one_smul, neg_one_smul, ← sub_eq_add_neg] using!
    gram_linear U V 1 (-1) hf hg

theorem gram_add (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    gram U V (f + g) x = gram U V f x + gram U V g x := by
  simpa only [one_mul, one_smul] using! gram_linear U V 1 1 hf hg

end Kahler.ComplexHessian
