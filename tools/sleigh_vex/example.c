#include <stdint.h>

uint32_t adjust(int32_t x, uint32_t base) {
    if (x < -5)
        return base - (uint32_t)x;
    return base + (uint32_t)x;
}

uint64_t fold(uint16_t *data, unsigned n, uint64_t factor) {
    uint64_t total = 1;
    for (unsigned i = 0; i < n; ++i) {
        total = factor * total + data[i];
        data[i] = (uint16_t)total;
    }
    return total;
}

int main(void) {
    return 0;
}
