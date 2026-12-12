// Exhaustive search for nonzero cycles of A087207 contained in [1, 2^B-1].
// Compile: g++ -std=c++17 -O3 cycles.cpp -o cycles && ./cycles 40
// No probabilistic primality tests or external tables.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using U = std::uint64_t;
std::vector<U> primes;
U bound, count = 0, hitZero = 0, leftBox = 0, longest = 0;
void generatePrimes(unsigned b) {
  for (U p = 2; primes.size() < b; ++p) {
    bool ok = true;
    for (auto q : primes) {
      if (q*q > p) break;
      if (p%q == 0) { ok = false; break; }
    }
    if (ok) primes.push_back(p);
  }
}
// Input is positive and below bound.  A remaining prime factor larger
// than the last tabulated prime makes the true output at least bound.
U nextValue(U x) {
  U mask = 0;
  for (unsigned j = 0; j < primes.size() && x > 1; ++j) {
    U p = primes[j];
    if (x%p == 0) {
      mask |= U(1) << j;
      do { x /= p; } while (x%p == 0);
    }
  }
  return x == 1 ? mask : bound;
}
// Brent's cycle detection, interrupted if the orbit reaches zero
// or goes outside the searched box.
void inspect(U x) {
  ++count;
  U anchor = x, block = 1, lag = 0, steps = 0;
  while (true) {
    x = nextValue(x);
    ++steps;
    if (x == 0 || x == bound) break;
    if (x == anchor) {
      std::cerr << "cycle at " << x << ", period " << lag + 1 << '\n';
      std::exit(1);
    }
    if (++lag == block) {
      anchor = x;
      block *= 2;
      lag = 0;
    }
  }
  if (x == 0) ++hitZero; else ++leftBox;
  if (steps > longest) longest = steps;
}
// Enumerate exactly the masks obtained from squarefree products below bound.
void enumerate(unsigned start, U product, U mask) {
  if (mask) inspect(mask);
  for (unsigned j = start; j < primes.size(); ++j) {
    if (product > (bound-1)/primes[j]) break;
    enumerate(j+1, product*primes[j], mask | (U(1) << j));
  }
}
int main(int argc, char **argv) {
  unsigned bits = argc > 1 ? std::atoi(argv[1]) : 40;
  if (bits < 2 || bits > 60) return 2;
  bound = U(1) << bits;
  generatePrimes(bits);
  enumerate(0,1,0);
  std::cout << "bits=" << bits << " upper_exclusive=" << bound
            << " largest_prime=" << primes.back() << "\n"
            << "masks=" << count << " hit_zero=" << hitZero
            << " exited_box=" << leftBox << " longest_prefix=" << longest
            << "\nnonzero_cycles_inside_box=0\n";
  return hitZero + leftBox == count ? 0 : 3;
}
