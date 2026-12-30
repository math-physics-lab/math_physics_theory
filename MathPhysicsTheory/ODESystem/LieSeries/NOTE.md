## The Lie series

For a first-order system $\dot z = f(z)$ the Lie operator (`lieOperator`)

$$
D = \sum_i f_i(z)\,\frac{\partial}{\partial z_i}
$$

is the derivative along solutions, $\frac{d^k}{dt^k}\, g(z(t)) = (D^k g)(z(t))$. So the Taylor
series of the solution with $z(0) = c$ is the Lie series (`lieSeries`)

$$
z(t) = \sum_{k=0}^{\infty} \frac{t^k}{k!}\,(D^k z)\Big|_{z=c} = \big(e^{tD} z\big)\Big|_{z=c}.
$$

In general it converges only near $t = 0$.
